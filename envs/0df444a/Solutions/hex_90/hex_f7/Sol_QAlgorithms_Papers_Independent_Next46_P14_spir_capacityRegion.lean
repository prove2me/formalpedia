-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P14.spir_capacityRegion
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T05:33:30.169955+00:00
-- url     : https://prove2.me/submissions/79f005a0-0df7-4665-a1cf-6200ee95ebe8

import Definitions.hex_bd.hex_63.Def_QAlgorithms_Papers_Independent_Next46_P14
import Mathlib
/-
QAlgorithms.Papers.Independent.Next46.P14.spir_capacityRegion
90f749a0-f304-479d-9eac-604f333816f4

Let E be the largest multiplier. At L=(N−1)s use Es rows with one baseline
server and N−1 data servers. Pad the desired message to EL symbols and
assign the entries to the data cells. The user draws a uniform function
from databases to Es-vectors and translates it at each data server by that
column of the desired message as a function of the database. Each server
evaluates the received function on the true database and adds the same
uniform Es-vector. Query translation preserves user privacy. Replacing
the masked baseline by fresh randomness simulates the entire user view
given just the desired message. Row differences decode with zero error.
The normalized cost is EN/(N−1) and shared entropy is Es.

For the converse choose a longest message k and any other message j.
Replacing message j by its decoded value makes the full user view at j
jointly invariant with the reconstructed database under translations
of message k, by database privacy. User privacy then bounds the change
of any single-server test on the true database, query and answer by
twice the error at j. Use the likelihood comparison test to bound the
average total variation between the translated answer laws.

Choose a supported user seed and reference database by averaging. Vary k
over M=p^(EL) possibilities. Trim decoding errors and subtract the excess
of each marginal over the reference marginal proportionally, flooring at
zero. Total mass retained is at least Mu, where u=1−e_k−2N e_j. The
retained joint masses have disjoint decoding regions and each is bounded
by every corresponding reference marginal. Summing one such bound gives
Mu ≤ p^(D−d_i) for every omitted server i. Multiplying all N bounds and
summing gives a power sum at most one. For retained mass r from original
atom a, log t ≤ t−1 yields
r(log M+N) ≤ M r^N + (N−1)(a−a log a).
Answer entropy is bounded by shared-seed entropy under deterministic
postprocessing. These bounds hold for countable seeds and query-dependent
answer lengths. Along a reliable sequence u tends to one, forcing cost
at least EN/(N−1) and budget at least 1/(N−1). The operational region
follows from the cost infimum, including closure and the zero convention.
-/

noncomputable section
open scoped ENNReal NNReal Topology
open QAlgorithms.Papers.Independent.Next46.P14
namespace SPIRCode

variable {A B : Type}

def enc [Fintype A] (x : A) : ℕ := (Fintype.equivFin A x).val
def unpack (A : Type) [Fintype A] [Nonempty A] : ℕ → A := Function.invFun enc
lemma enc_inj [Fintype A] : Function.Injective (enc (A := A)) :=
  Fin.val_injective.comp (Fintype.equivFin A).injective
@[simp] lemma unpack_enc [Fintype A] [Nonempty A] (x : A) : unpack A (enc x) = x :=
  Function.leftInverse_invFun enc_inj x

abbrev U (A : Type) [Fintype A] [Nonempty A] := PMF.uniformOfFintype A
def seed (A : Type) [Fintype A] [Nonempty A] : PMF ℕ := (U A).map enc

lemma seed_at [Fintype A] [Nonempty A] (x : A) :
    seed A (enc x) = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  unfold seed
  rw [PMF.map_apply, tsum_eq_single x]
  · simp [U]
  · intro y hy
    exact if_neg (fun h => hy (enc_inj h).symm)

lemma uniform_equiv [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A ≃ B) :
    (U A).map e = U B := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [U, Fintype.card_congr e]
  · intro x hx
    exact if_neg (fun h => hx (by rw [h, e.symm_apply_apply]))

lemma uniform_bind [Fintype A] [Nonempty A] (e : A ≃ A) (f : A → PMF B) :
    ((U A).bind fun x => f (e x)) = (U A).bind f := by
  simpa only [PMF.bind_map, Function.comp_def] using congrArg (fun p : PMF A => p.bind f)
    (uniform_equiv e)

lemma prod_uniform [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    U (A × B) = ((U A).bind fun x => (U B).map fun y => (x,y)) := by
  classical
  ext ⟨x,y⟩
  rw [PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp [U, Fintype.card_prod, ENNReal.mul_inv]
    · intro b hb
      simp [Ne.symm hb]
  · intro a ha
    simp [PMF.map_apply, Ne.symm ha]

end SPIRCode

end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace SPIRCode
variable {m : SpirParameters} {L t q : ℕ}

abbrev Pad (m : SpirParameters) (t : ℕ) := Fin t → ZMod m.p
abbrev Mask (m : SpirParameters) (L t : ℕ) := Messages m L → Pad m t

structure Layout (m : SpirParameters) (L t q : ℕ) where
  pos : Fin t ⊕ Fin q ↪ Fin m.N × Fin t
  base : ∀ j, (pos (.inl j)).2 = j
  slot : ∀ k, Fin (m.ell k * L) ↪ Fin q

lemma layout_exists (h : q ≤ (m.N - 1) * t) (hs : ∀ k, m.ell k * L ≤ q) :
    Nonempty (Layout m L t q) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin q) (β := Fin (m.N - 1) × Fin t) (by simpa using h)
  let f : Fin t ⊕ Fin q → Fin m.N × Fin t := Sum.elim
    (fun j => (⟨0,m.N_pos⟩,j))
    (fun x => (⟨(e x).1.val + 1, by have := (e x).1.isLt; omega⟩, (e x).2))
  have hf : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y <;> simp [f, Fin.ext_iff] at hxy ⊢
    · exact hxy
    · exact congrArg Fin.val <| e.injective (Prod.ext (Fin.ext hxy.1) (Fin.ext hxy.2))
  exact ⟨⟨⟨f,hf⟩, fun _ => rfl, fun k => Fin.castLEEmb (hs k)⟩⟩

namespace Layout
variable (a : Layout m L t q)
abbrev dest (g : Fin t ⊕ Fin q) := (a.pos g).1
abbrev Fiber (i : Fin m.N) := {g // a.dest g = i}
def lab (k : Fin m.K) (x : Message m L k) : Fin t ⊕ Fin q → ZMod m.p :=
  Sum.elim 0 (Function.extend (a.slot k) x 0)
def shift (k : Fin m.K) (i : Fin m.N) : Mask m L t :=
  fun w j => Function.extend a.pos (a.lab k (w k)) 0 (i,j)
def emit (i : Fin m.N) (v : Fin t ⊕ Fin q → ZMod m.p) :=
  List.ofFn fun j => v ((Fintype.equivFin (a.Fiber i)).symm j).val
def read (ans : Fin m.N → List (ZMod m.p)) (g : Fin t ⊕ Fin q) : ZMod m.p :=
  Function.invFun (@List.ofFn (ZMod m.p) (Fintype.card (a.Fiber (a.dest g))))
    (ans (a.dest g)) (Fintype.equivFin _ (⟨g,rfl⟩ : a.Fiber (a.dest g)))

lemma read_emit (v : Fin t ⊕ Fin q → ZMod m.p) (g : Fin t ⊕ Fin q) :
    a.read (fun i => a.emit i v) g = v g := by
  unfold read emit
  rw [Function.leftInverse_invFun List.ofFn_injective, Equiv.symm_apply_apply]

def transcript (k : Fin m.K) (x : Message m L k) (r : Pad m t) :=
  fun i => a.emit i fun g => r (a.pos g).2 + a.lab k x g
def recover (k : Fin m.K) (ans : Fin m.N → List (ZMod m.p)) : Message m L k :=
  fun j => let g := Sum.inr (a.slot k j)
           a.read ans g - a.read ans (.inl (a.pos g).2)
lemma recover_ok (k : Fin m.K) (x : Message m L k) (r : Pad m t) :
    a.recover k (a.transcript k x r) = x := by
  funext j
  unfold transcript
  simp [recover,read_emit,a.base,lab,(a.slot k).injective.extend_apply]

lemma count : (∑ i, Fintype.card (a.Fiber i)) = t + q := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv a.dest)]
  simp

def protocol (hL : 0 < L) : SpirProtocol m L where
  length_pos := hL
  userSeed := seed (Mask m L t)
  sharedSeed := seed (Pad m t)
  query k h i := enc (unpack (Mask m L t) h + a.shift k i)
  format i _ := Fintype.card (a.Fiber i)
  answer i c w s := a.emit i fun g =>
    (unpack (Mask m L t) c w + unpack (Pad m t) s) (a.pos g).2
  answer_length := by intros; simp [emit]
  decode k _ _ := a.recover k
  download := t + q
  download_bound := fun _ _ _ => a.count.le
  download_attained := by
    obtain ⟨h,hh⟩ := (seed (Mask m L t)).support_nonempty
    exact ⟨⟨0,m.K_pos⟩,h,hh,a.count⟩
end Layout
end SPIRCode

end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace SPIRCode
variable {m : SpirParameters} {L t q : ℕ}

lemma pad_entropy (m : SpirParameters) (t : ℕ) :
    spirEntropy m.p (seed (Pad m t)) = t := by
  let P := seed (Pad m t)
  have hlog : 0 < Real.log (m.p:ℝ) := Real.log_pos (by exact_mod_cast m.prime.one_lt)
  have point (n : ℕ) :
      ENNReal.ofReal (-(P n).toReal * Real.log (P n).toReal / Real.log (m.p:ℝ)) =
        P n * t := by
    by_cases hn : n ∈ P.support
    · obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff enc (U (Pad m t)) n).mp hn
      have h1 : Real.log (P (enc x)).toReal = -(t * Real.log (m.p:ℝ)) := by
        unfold P
        rw [seed_at, ENNReal.toReal_inv, Real.log_inv]
        simp [Pad,ZMod.card,Real.log_pow]
      rw [h1, neg_mul_neg, ← mul_assoc, mul_div_cancel_right₀ _ hlog.ne',
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P.apply_ne_top _),
        ENNReal.ofReal_natCast]
    · simp [(P.apply_eq_zero_iff n).mpr hn]
  unfold spirEntropy
  unfold P at point
  simp_rw [point, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

namespace Layout
variable (a : Layout m L t q) (hL : 0 < L)
lemma law {B : Type} (f : Messages m L × ℕ × ℕ → B) :
    (dataLaw (a.protocol hL)).map f = ((U (Messages m L)).bind fun w =>
      (U (Mask m L t)).bind fun H => (U (Pad m t)).map fun S => f (w,enc H,enc S)) := by
  simp only [dataLaw,protocol,seed,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,U]

lemma actual (k : Fin m.K) (w : Messages m L) (H : Mask m L t) (S : Pad m t) :
    (fun i => observedAnswer (a.protocol hL) k i (w,enc H,enc S)) =
      a.transcript k (w k) (H w + S) := by
  funext i
  simp only [observedAnswer, protocol, unpack_enc, transcript, emit]
  apply congrArg List.ofFn
  funext j
  let g := (Fintype.equivFin (a.Fiber i)).symm j
  have hg : (i,(a.pos g.val).2) = a.pos g.val := Prod.ext g.property.symm rfl
  simp only [Pi.add_apply,shift]
  dsimp [g] at hg
  rw [hg, a.pos.injective.extend_apply]
  abel

lemma correct : ZeroError (a.protocol hL) := by
  intro k
  unfold errorProbability
  rw [law]
  have hv (w : Messages m L) (H : Mask m L t) (S : Pad m t) :
      (a.protocol hL).decode k (enc H) ((a.protocol hL).query k (enc H))
        (fun i => observedAnswer (a.protocol hL) k i (w,enc H,enc S)) = w k := by
    rw [actual]
    exact a.recover_ok k _ _
  simp only [hv,ne_eq,not_true_eq_false,decide_false]
  change (((U _).bind fun _ : Messages m L => (U _).bind fun _ : Mask m L t =>
    (U (Pad m t)).map (Function.const _ false)) true).toReal = 0
  simp [PMF.map_const,PMF.bind_const]

lemma private_user : UserPrivate (a.protocol hL) := by
  intro k l i
  rw [law, law]
  apply congrArg (PMF.bind _)
  funext w
  let f := fun H : Mask m L t => (U (Pad m t)).map fun S =>
    (enc H,a.emit i (fun g => (H w + S) (a.pos g).2),w,enc S)
  simp only [serverView,observedAnswer,protocol,unpack_enc]
  exact (uniform_bind (Equiv.addRight (a.shift k i)) f).trans
    (uniform_bind (Equiv.addRight (a.shift l i)) f).symm
end Layout
end SPIRCode

end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace SPIRCode
variable {A B C D : Type}

def pairLaw (p : PMF A) (r : PMF B) :=
  p.bind fun x => r.map fun y => (x,y)
lemma factor (p : PMF A) (r : PMF B) (s : PMF C) (X : C → A) (Y : C → B)
    (h : s.map (fun x => (X x,Y x)) = pairLaw p r) : Independent s X Y := by
  have h₁ := congrArg (fun u : PMF (A × B) => u.map Prod.fst) h
  have h₂ := congrArg (fun u : PMF (A × B) => u.map Prod.snd) h
  have const {E F : Type} (q : PMF E) (x : F) :
      q.map (fun _ => x) = PMF.pure x := PMF.map_const _ _
  simp only [pairLaw,PMF.map_bind,PMF.map_comp,Function.comp_def,const,PMF.bind_pure] at h₁
  simp only [pairLaw,PMF.map_bind,PMF.map_comp,Function.comp_def,
    PMF.bind_const] at h₂
  intro a b
  rw [h,h₁,h₂]
  unfold pairLaw
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro y hy
      simp [Ne.symm hy]
  · intro x hx
    simp [PMF.map_apply,Ne.symm hx]

lemma split_uniform [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Fintype C] [Nonempty C] (e : C ≃ A × B) (K : A → PMF D) :
    ((U C).bind fun w => (K (e w).1).map fun y => ((e w).2,y)) =
      pairLaw (U B) ((U A).bind K) := by
  let f := fun z : A × B => (K z.1).map fun y => (z.2,y)
  change (U C).bind (f ∘ e) = _
  rw [← PMF.bind_map, uniform_equiv, prod_uniform, PMF.bind_bind]
  simp only [PMF.bind_map, f, Function.comp_def, pairLaw, PMF.map_bind]
  exact PMF.bind_comm _ _ (fun x v => (K x).map fun y => (v,y))
end SPIRCode

end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace SPIRCode.Layout
variable {m : SpirParameters} {L t q : ℕ} (a : Layout m L t q) (hL : 0 < L)

def sim (k : Fin m.K) (x : Message m L k) (H : Mask m L t) (R : Pad m t) :=
  ((a.protocol hL).query k (enc H), a.transcript k x R, enc H)
def kernel (k : Fin m.K) (x : Message m L k) :=
  (U (Mask m L t)).bind fun H => (U (Pad m t)).map (a.sim hL k x H)

lemma private_db : DatabasePrivate (a.protocol hL) := by
  intro k
  let e := Equiv.piSplitAt k (Message m L)
  apply factor (U ((j : {j : Fin m.K // j ≠ k}) → Message m L j.val))
    ((U (Message m L k)).bind (a.kernel hL k))
  rw [law, ← split_uniform e (a.kernel hL k)]
  apply congrArg (PMF.bind _)
  funext w
  unfold kernel
  rw [PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext H
  let f := fun r => ((e w).2, a.sim hL k (w k) H r)
  have h := congrArg (fun p : PMF (Pad m t) => p.map f)
    (uniform_equiv (Equiv.addLeft (H w)))
  simp only [PMF.map_comp,Function.comp_def] at h ⊢
  simp only [userView, actual]
  exact h

end SPIRCode.Layout

end

noncomputable section
open Filter QAlgorithms.Papers.Independent.Next46.P14 SPIRCode
open scoped ENNReal Topology
namespace Achieve

lemma largest_pos (m : SpirParameters) : 0 < largestMultiplier m :=
  let j : Fin m.K := ⟨0,m.K_pos⟩
  (m.ell_pos j).trans_le (Finset.le_sup (f := m.ell) (Finset.mem_univ j))

lemma block (m : SpirParameters) (hN : 2 ≤ m.N) (rho : ℝ)
    (hrho : 1 / ((m.N:ℝ)-1) ≤ rho) (s : ℕ) (hs : 0 < s) :
    ∃ b : SpirProtocol m ((m.N - 1) * s), Private b ∧ ZeroError b ∧ WithinBudget b rho ∧
      b.download = largestMultiplier m * m.N * s ∧
      spirEntropy m.p b.sharedSeed = ((largestMultiplier m * s : ℕ) : ℝ≥0∞) := by
  let E := largestMultiplier m
  let L := (m.N - 1) * s
  have hn : 0 < m.N - 1 := by omega
  have hl : 0 < L := Nat.mul_pos hn hs
  obtain ⟨a⟩ := layout_exists (m := m) (L := L) (t := E*s) (q := E*L)
    (by unfold L; exact le_of_eq (by ring))
    (fun k => Nat.mul_le_mul_right _ (Finset.le_sup (f := m.ell) (Finset.mem_univ k)))
  have he : spirEntropy m.p (a.protocol hl).sharedSeed = ((E*s:ℕ):ℝ≥0∞) := pad_entropy m _
  refine ⟨a.protocol hl, ⟨a.private_user hl,a.private_db hl⟩,a.correct hl,?_,?_,he⟩
  · unfold WithinBudget
    rw [he, ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hnr : (2:ℝ) ≤ m.N := by exact_mod_cast hN
    have hp : 0 < (m.N:ℝ) - 1 := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right hrho (by positivity))
    unfold E
    push_cast [Nat.cast_sub (show 1 ≤ m.N by omega)]
    apply le_of_eq
    field_simp
  · change E*s + E*((m.N - 1)*s) = E*m.N*s
    calc
      _ = E*((m.N - 1)+1)*s := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega)]

lemma cost (m : SpirParameters) (hN : 2 ≤ m.N) (rho : ℝ)
    (hrho : 1 / ((m.N:ℝ)-1) ≤ rho) :
    CostAchievable m rho ((largestMultiplier m : ℝ) * m.N / ((m.N : ℝ) - 1)) := by
  have hn : 0 < m.N - 1 := by omega
  have hnr : (2:ℝ) ≤ m.N := by exact_mod_cast hN
  have hp : 0 < (m.N:ℝ) - 1 := by linarith
  choose b hpv hz hb hd he using fun i : ℕ => block m hN rho hrho (i+1) (by omega)
  let a : ReliableSequence m := {
    length := fun i => (m.N - 1) * (i+1)
    block := b
    grows := tendsto_atTop_mono (f := fun i : ℕ => i) (fun i =>
      (Nat.le_succ i).trans (Nat.le_mul_of_pos_left _ hn)) tendsto_id
    privacy := hpv
    reliability := fun k => by
      simp_rw [show ∀ i, errorProbability (b i) k = 0 from fun i => hz i k]
      exact tendsto_const_nhds }
  refine ⟨by positivity,a,hb,fun i => ?_⟩
  change ((b i).download:ℝ) / (((m.N-1)*(i+1):ℕ):ℝ) ≤ _
  rw [hd]
  push_cast [Nat.cast_sub (show 1 ≤ m.N by omega)]
  exact le_of_eq (by field_simp)
end Achieve
end

noncomputable section
open scoped ENNReal Topology
open Filter QAlgorithms.Papers.Independent.Next46.P14
namespace SPIRCost

variable {m : SpirParameters} {rho c : ℝ}

def box (m : SpirParameters) (c : ℝ) : Set (Fin m.K → ℝ) :=
  {R | ∀ k, 0 ≤ R k ∧ R k ≤ (m.ell k : ℝ) / c}

private def reindex (a : ReliableSequence m) (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    ReliableSequence m where
  length t := a.length (f t)
  block t := a.block (f t)
  grows := a.grows.comp hf
  privacy t := a.privacy (f t)
  reliability k := (a.reliability k).comp hf

/-- A single positive uniform rate guarantee certifies a finite cost for the
same sequence, including when the remaining coordinates have rate zero. -/
theorem cost_of_positive {R : Fin m.K → ℝ} (h : SpirAchievable m rho R)
    (k : Fin m.K) (hk : 0 < R k) : CostAchievable m rho ((m.ell k : ℝ) / R k) := by
  obtain ⟨_, a, ha, hr⟩ := h
  refine ⟨by positivity, a, ha, fun t => ?_⟩
  have hL : (0 : ℝ) < a.length t := by exact_mod_cast (a.block t).length_pos
  have hD : (0 : ℝ) < (a.block t).download := by
    by_contra! hD
    have hz := le_antisymm hD (Nat.cast_nonneg _)
    have hw := hr t k
    simp only [spirRate, hz, div_zero] at hw
    exact hk.not_ge hw
  have hw := hr t k
  simp only [spirRate, Nat.cast_mul] at hw
  rw [div_le_div_iff₀ hL hk, mul_comm _ (R k)]
  exact (le_div_iff₀ hD).mp hw

theorem region_top (h : minimumNormalizedDownload m rho = ⊤) :
    spirCapacityRegion m rho = {0} := by
  have eq : {R | SpirAchievable m rho R} ⊆ ({0} : Set (Fin m.K → ℝ)) := by
    intro R hr
    change SpirAchievable m rho R at hr
    apply Set.mem_singleton_iff.mpr
    funext k
    apply le_antisymm _ (hr.1 k)
    by_contra! hp
    have hcost := cost_of_positive hr k hp
    have hle : minimumNormalizedDownload m rho ≤ ENNReal.ofReal ((m.ell k : ℝ) / R k) :=
      sInf_le ⟨_, hcost, rfl⟩
    rw [h] at hle
    exact ENNReal.ofReal_ne_top (top_unique hle)
  unfold spirCapacityRegion
  rw [Set.union_eq_self_of_subset_right eq, closure_singleton]

/-- The mass of error is at least one half when there are no answer symbols.
Pair every database with its translate by one in every symbol. -/
theorem silent_error {L : ℕ} (b : SpirProtocol m L) (hz : b.download = 0)
    (k : Fin m.K) : 1/2 ≤ errorProbability b k := by
  classical
  let _ : Fact (1 < m.p) := ⟨m.prime.one_lt⟩
  let P := PMF.uniformOfFintype (Messages m L)
  let err := fun x : Messages m L × ℕ × ℕ =>
    decide (b.decode k x.2.1 (b.query k x.2.1) (fun n => observedAnswer b k n x) ≠ x.1 k)
  let E := (dataLaw b).map err
  let f := fun (w : Messages m L) (h s : ℕ) =>
    @ite ℝ≥0∞ (true = err (w,h,s)) (Classical.propDecidable _) (b.sharedSeed s) 0
  let g := fun w : Messages m L =>
    P w * ∑' h, b.userSeed h * ∑' s, f w h s
  have he : E true = ∑' w, g w := by
    simp only [E, dataLaw, PMF.map_bind, PMF.bind_apply, PMF.map_comp,
      PMF.map_apply, Function.comp_apply, g, P, f]
  have empty (w : Messages m L) (h s : ℕ) (hs : b.userSeed h ≠ 0) (n : Fin m.N) :
      observedAnswer b k n (w,h,s) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [observedAnswer, b.answer_length]
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum
      (f := fun i => b.format i (b.query k h i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ n)).trans ((b.download_bound k h hs).trans hz.le))
  let e : Equiv.Perm (Messages m L) := Equiv.addRight 1
  have diff (w : Messages m L) : (e w) k ≠ w k := by
    intro h
    let i : Fin (m.ell k * L) := ⟨0, Nat.mul_pos (m.ell_pos k) b.length_pos⟩
    have hd : w k i + 1 = w k i := congrFun h i
    exact one_ne_zero (add_left_cancel (hd.trans (add_zero _).symm))
  have pair (w : Messages m L) : P w ≤ g w + g (e w) := by
    have hu : P (e w) = P w := by simp [P, PMF.uniformOfFintype_apply]
    dsimp only [g]
    rw [hu, ← mul_add, ← ENNReal.tsum_add]
    apply le_mul_of_one_le_right'
    rw [← b.userSeed.tsum_coe]
    apply ENNReal.tsum_le_tsum
    intro h
    rw [← mul_add, ← ENNReal.tsum_add]
    by_cases hs : b.userSeed h = 0
    · simp [hs]
    apply le_mul_of_one_le_right'
    rw [← b.sharedSeed.tsum_coe]
    apply ENNReal.tsum_le_tsum
    intro s
    by_cases hh : b.decode k h (b.query k h) (fun _ => []) = w k
    · simp [f, err, empty _ _ _ hs, hh, (diff w).symm]
    · simp [f, err, empty _ _ _ hs, hh]
  have hbound : (1 : ℝ≥0∞) ≤ E true + E true := by
    rw [he]
    calc
      _ = ∑' w, P w := P.tsum_coe.symm
      _ ≤ ∑' w, (g w + g (e w)) := ENNReal.tsum_le_tsum pair
      _ = _ := by rw [ENNReal.tsum_add, e.tsum_eq g]
  have hf := E.apply_ne_top true
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,hf⟩) hbound
  rw [ENNReal.toReal_add hf hf, ENNReal.toReal_one] at ht
  change 1/2 ≤ (E true).toReal
  linarith


theorem eventually_positive (a : ReliableSequence m) :
    ∀ᶠ t in atTop, 0 < (a.block t).download := by
  let k : Fin m.K := ⟨0, m.K_pos⟩
  filter_upwards [(a.reliability k).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht
  exact Nat.pos_of_ne_zero fun hz => (silent_error (a.block t) hz k).not_gt ht

theorem positive_cost (ha : CostAchievable m rho c) : 0 < c := by
  obtain ⟨_, a, _, h⟩ := ha
  obtain ⟨t, ht⟩ := (eventually_positive a).exists
  have hl := (a.block t).length_pos
  exact lt_of_lt_of_le (by positivity) (h t)

theorem rate_of_cost (hc : 0 < c)
    (ha : CostAchievable m rho c) {R : Fin m.K → ℝ} (hr : R ∈ box m c) :
    SpirAchievable m rho R := by
  obtain ⟨_, a, hb, hd⟩ := ha
  obtain ⟨n, hn⟩ := eventually_atTop.1 (eventually_positive a)
  refine ⟨fun k => (hr k).1, reindex a (fun t => t+n) (tendsto_add_atTop_nat n),
    fun t => hb (t+n), fun t k => ?_⟩
  change R k ≤ spirRate (a.block (t+n)) k
  refine (hr k).2.trans ?_
  have hL : (0 : ℝ) < a.length (t+n) := by exact_mod_cast (a.block (t+n)).length_pos
  have hD : (0 : ℝ) < (a.block (t+n)).download := by exact_mod_cast hn _ (by omega : n ≤ t+n)
  simp only [spirRate, Nat.cast_mul]
  rw [div_le_div_iff₀ hc hD, mul_assoc, mul_comm _ c]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp (hd (t+n))) (Nat.cast_nonneg _)

private theorem closed_box (m : SpirParameters) (c : ℝ) : IsClosed (box m c) := by
  unfold box
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro k
  exact (isClosed_le continuous_const (continuous_apply k)).inter
    (isClosed_le (continuous_apply k) continuous_const)


theorem region_subset_iff (hc : 0 < c) :
    spirCapacityRegion m rho ⊆ box m c ↔ ENNReal.ofReal c ≤ minimumNormalizedDownload m rho := by
  constructor
  · intro sub
    apply le_sInf
    rintro _ ⟨d, hd, rfl⟩
    have hdpos := positive_cost hd
    let R := fun i => (m.ell i : ℝ) / d
    have hR : R ∈ box m d := fun _ => ⟨by unfold R; positivity, le_rfl⟩
    have hmem : R ∈ spirCapacityRegion m rho :=
      subset_closure (Or.inr (rate_of_cost hdpos hd hR))
    let k : Fin m.K := ⟨0, m.K_pos⟩
    have hle : (m.ell k : ℝ) / d ≤ (m.ell k : ℝ) / c := (sub hmem k).2
    have hp : (0:ℝ) < m.ell k := by exact_mod_cast m.ell_pos k
    rw [div_le_div_iff₀ hdpos hc] at hle
    exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left hle hp)
  · intro h
    apply closure_minimal _ (closed_box m c)
    intro R hR k
    rcases hR with hzero | ha
    · rw [Set.mem_singleton_iff] at hzero
      subst R
      exact ⟨le_rfl, div_nonneg (Nat.cast_nonneg _) hc.le⟩
    · change SpirAchievable m rho R at ha
      refine ⟨ha.1 k, ?_⟩
      rcases (ha.1 k).eq_or_lt with he | hk
      · rw [← he]
        positivity
      have hw := cost_of_positive ha k hk
      have hle : minimumNormalizedDownload m rho ≤ ENNReal.ofReal ((m.ell k : ℝ) / R k) :=
        sInf_le ⟨_, hw, rfl⟩
      have bound := h.trans hle
      rw [ENNReal.ofReal_le_ofReal_iff hw.1, le_div_iff₀ hk] at bound
      rw [le_div_iff₀ hc, mul_comm]
      exact bound

/-- Positive minimum normalized download characterizes all simultaneous lower
rate guarantees after closure, without requiring attainment of that minimum. -/
theorem region_of_inf (hc : 0 < c)
    (h : minimumNormalizedDownload m rho = ENNReal.ofReal c) :
    spirCapacityRegion m rho = box m c := by
  apply Set.Subset.antisymm ((region_subset_iff hc).mpr h.ge)
  · intro R hR
    have ht : Tendsto (fun x : ℝ => fun k => x * R k) (𝓝[<] (1:ℝ)) (𝓝 R) := by
      apply tendsto_pi_nhds.mpr
      intro k
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[<] (1:ℝ)) (𝓝 1)).mul_const (R k))
    apply mem_closure_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
    right
    have hx0 := hx.1
    have hs : c < c / x := (lt_div_iff₀ hx0).mpr (mul_lt_of_lt_one_right hc hx.2)
    have hlt : minimumNormalizedDownload m rho < ENNReal.ofReal (c / x) :=
      h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hc.trans hs)).mpr hs)
    obtain ⟨_, ⟨d, hd, rfl⟩, hsmall⟩ := sInf_lt_iff.mp hlt
    have hdpos := positive_cost hd
    have hdc := (ENNReal.ofReal_lt_ofReal_iff (hc.trans hs)).mp hsmall
    apply rate_of_cost hdpos hd
    intro k
    refine ⟨mul_nonneg hx0.le (hR k).1, ?_⟩
    calc
      _ ≤ x * ((m.ell k : ℝ) / c) := mul_le_mul_of_nonneg_left (hR k).2 hx0.le
      _ = (m.ell k : ℝ) / (c / x) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdpos hdc.le

theorem region_iff (hc : 0 < c) :
    spirCapacityRegion m rho = box m c ↔ minimumNormalizedDownload m rho = ENNReal.ofReal c := by
  refine ⟨fun h => le_antisymm ?_ ((region_subset_iff hc).mp h.subset), region_of_inf hc⟩
  by_contra! hlt
  obtain ⟨d, hd, hcd, hdm⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hcd' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc.le).mp hcd
  have sub := (region_subset_iff (hc.trans hcd')).mpr hdm.le
  rw [h] at sub
  let R := fun i => (m.ell i : ℝ) / c
  have hr : R ∈ box m c := fun _ => ⟨by unfold R; positivity, le_rfl⟩
  let k : Fin m.K := ⟨0, m.K_pos⟩
  have hp : (0:ℝ) < m.ell k := by exact_mod_cast m.ell_pos k
  exact (div_lt_div_of_pos_left hp hc hcd').not_ge (sub hr k).2

theorem zero_region_iff :
    spirCapacityRegion m rho = {0} ↔ minimumNormalizedDownload m rho = ⊤ := by
  refine ⟨fun h => ?_, region_top⟩
  apply top_unique
  apply le_sInf
  rintro _ ⟨d, hd, rfl⟩
  have hp := positive_cost hd
  let k : Fin m.K := ⟨0,m.K_pos⟩
  let R := fun i => (m.ell i : ℝ) / d
  have hR : R ∈ box m d := fun _ => ⟨by unfold R; positivity, le_rfl⟩
  have hmem : R ∈ spirCapacityRegion m rho :=
    subset_closure (Or.inr (rate_of_cost hp hd hR))
  rw [h, Set.mem_singleton_iff] at hmem
  have hk : (0 : ℝ) < R k := div_pos (by exact_mod_cast m.ell_pos k) hp
  exact False.elim (hk.ne' (congrFun hmem k))

/-- The published region formula is equivalent to a scalar statement, with
infinite cost denoting absence of any finite uniform download guarantee. -/
theorem capacity_region_iff_download (m : SpirParameters) (hN : 2 ≤ m.N) (rho : ℝ) :
    (spirCapacityRegion m rho =
      if 1 / ((m.N : ℝ) - 1) ≤ rho then
        {R | ∀ k, 0 ≤ R k ∧ R k ≤
          (m.ell k : ℝ) / (largestMultiplier m : ℝ) * (1 - 1 / (m.N : ℝ))}
      else {0}) ↔
    minimumNormalizedDownload m rho =
      if 1 / ((m.N : ℝ) - 1) ≤ rho then
        ENNReal.ofReal ((largestMultiplier m : ℝ) * m.N / ((m.N : ℝ) - 1))
      else ⊤ := by
  split
  · have hn : (1:ℝ) < m.N := by exact_mod_cast hN
    have hn' : (0:ℝ) < m.N := by linarith
    let k : Fin m.K := ⟨0,m.K_pos⟩
    have hl : 0 < largestMultiplier m :=
      (m.ell_pos k).trans_le (Finset.le_sup (f := m.ell) (Finset.mem_univ k))
    have hc : 0 < (largestMultiplier m : ℝ) * m.N / ((m.N : ℝ) - 1) :=
      div_pos (by positivity) (sub_pos.mpr hn)
    rw [← region_iff hc]
    have eq (j : Fin m.K) : (m.ell j : ℝ) / (largestMultiplier m : ℝ) * (1 - 1 / (m.N : ℝ)) =
        (m.ell j : ℝ) / ((largestMultiplier m : ℝ) * m.N / ((m.N : ℝ) - 1)) := by
      have hn1 := sub_pos.mpr hn
      field_simp
    simp only [eq, box]
  · exact zero_region_iff


end SPIRCost
end


/-!
A finite-output trimming argument for vanishing-error SPIR.
For a fixed private seed and fixed undesired messages, X indexes the possible
values of the desired message and Y i is the alphabet at server i.
No bound on the number of shared or private seeds is needed.
-/
noncomputable section
open scoped BigOperators
namespace Trim
open Classical
variable {N : ℕ} {X : Type} [Fintype X] {Y : Fin N → Type} [∀ i, Fintype (Y i)]
abbrev Out (Y : Fin N → Type) := ∀ i, Y i

def marginal (a : Out Y → ℝ) (i : Fin N) (b : Y i) : ℝ :=
  ∑ y, if y i = b then a y else 0

lemma marginal_test (a : Out Y → ℝ) (i : Fin N) (f : Y i → ℝ) :
    ∑ y, a y * f (y i) = ∑ b, marginal a i b * f b := by
  simp only [marginal,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

lemma marginal_ge (a : Out Y → ℝ) (ha : ∀ y, 0 ≤ a y) (i : Fin N) (y : Out Y) :
    a y ≤ marginal a i (y i) := by
  unfold marginal
  have h (z : Out Y) (_ : z ∈ Finset.univ) : 0 ≤ if z i = y i then a z else 0 := by
    split <;> simp [ha]
  simpa using Finset.single_le_sum h (Finset.mem_univ y)

def tax (m q : ℝ) := max (m-q) 0 / m

lemma tax_spec {m q : ℝ} (hm : 0 ≤ m) (hq : 0 ≤ q) :
    0 ≤ tax m q ∧ m * tax m q = max (m-q) 0 := by
  refine ⟨div_nonneg (le_max_right ..) hm,?_⟩
  rcases hm.eq_or_lt with h | h
  · rw [← h,zero_mul,max_eq_right (by linarith)]
  · exact mul_div_cancel₀ _ h.ne'

variable (A : X → Out Y → ℝ) (Q : ∀ i, Y i → ℝ) (g : Out Y → X)
def loss (x : X) (i : Fin N) (b : Y i) := tax (marginal (A x) i b) (Q i b)
def excess (x : X) (i : Fin N) := ∑ b, max (marginal (A x) i b - Q i b) 0
def err (x : X) := ∑ y, if g y = x then (0:ℝ) else A x y
def kept (x : X) (y : Out Y) : ℝ :=
  if g y = x then max (A x y - ∑ i, A x y * loss A Q x i (y i)) 0 else 0

variable (ha : ∀ x y, 0 ≤ A x y) (hq : ∀ i b, 0 ≤ Q i b)
include ha hq
omit [Fintype X] in
lemma loss_spec (x : X) (i : Fin N) (b : Y i) :
    0 ≤ loss A Q x i b ∧
    marginal (A x) i b * loss A Q x i b = max (marginal (A x) i b - Q i b) 0 := by
  apply tax_spec _ (hq i b)
  exact Finset.sum_nonneg fun y _ => by split <;> simp [ha]

omit [Fintype X] in
lemma bounds (x : X) (y : Out Y) :
    0 ≤ kept A Q g x y ∧ kept A Q g x y ≤ A x y ∧ ∀ i, kept A Q g x y ≤ Q i (y i) := by
  have h (i : Fin N) (_ : i ∈ Finset.univ) : 0 ≤ A x y * loss A Q x i (y i) :=
    mul_nonneg (ha x y) (loss_spec A Q ha hq x i _).1
  unfold kept
  split
  · refine ⟨le_max_right ..,max_le (sub_le_self _ (Finset.sum_nonneg h)) (ha x y),fun i =>
      max_le ?_ (hq i _)⟩
    have hl := Finset.single_le_sum h (Finset.mem_univ i)
    have hm := marginal_ge (A x) (ha x) i y
    have hs := (loss_spec A Q ha hq x i (y i)).2
    by_cases ht : loss A Q x i (y i) ≤ 1
    · have he := le_max_left (marginal (A x) i (y i) - Q i (y i)) 0
      nlinarith only [hl,hs,he,mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ht)]
    · nlinarith only [hl, mul_le_mul_of_nonneg_left (le_of_not_ge ht) (ha x y), hq i (y i)]
  · exact ⟨le_rfl, ha x y, fun i => hq i _⟩

omit [Fintype X] in
lemma retained (x : X) (hn : ∑ y, A x y = 1) :
    1 - err A g x - ∑ i, excess A Q x i ≤ ∑ y, kept A Q g x y := by
  have ht (i : Fin N) : excess A Q x i = ∑ y, A x y * loss A Q x i (y i) := by
    rw [marginal_test]
    exact Finset.sum_congr rfl fun b _ => (loss_spec A Q ha hq x i b).2.symm
  simp_rw [ht]
  rw [Finset.sum_comm (f := fun i y => A x y * loss A Q x i (y i)), ← hn]
  unfold err
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro y _
  unfold kept
  split
  · rw [sub_zero]; exact le_max_left ..
  · rw [sub_self]; exact sub_le_self _ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (ha x y) (loss_spec A Q ha hq x i _).1)

lemma collision (hN : 1 ≤ N) (hn : ∀ i, ∑ b, Q i b = 1) :
    (∑ x, ∑ y, kept A Q g x y ^ N) ≤ 1 := by
  rw [Finset.sum_comm]
  have total : (∑ y : Out Y, ∏ i, Q i (y i)) = 1 := by
    rw [← Fintype.prod_sum (fun i b => Q i b)]
    simp [hn]
  rw [← total]
  apply Finset.sum_le_sum
  intro y _
  rw [Finset.sum_eq_single (g y)]
  · have h := bounds A Q g ha hq (g y) y
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (f := fun _ : Fin N => kept A Q g (g y) y) (g := fun i => Q i (y i))
      (fun _ _ => h.1) (fun i _ => h.2.2 i)
  · intro x _ hx
    simp [kept,Ne.symm hx,show N ≠ 0 by omega]
  · simp

lemma erased (i : Fin N) (hn : ∑ b, Q i b = 1) :
    (∑ x, ∑ y, kept A Q g x y) ≤
      (∏ j : {j : Fin N // j ≠ i}, (Fintype.card (Y j) : ℝ)) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ y : Out Y, Q i (y i) := by
      apply Finset.sum_le_sum
      intro y _
      rw [Finset.sum_eq_single (g y)]
      · exact (bounds A Q g ha hq (g y) y).2.2 i
      · intro x _ hx
        simp [kept,Ne.symm hx]
      · simp
    _ = ∑ z : Y i × (∀ j : {j : Fin N // j ≠ i}, Y j), Q i z.1 :=
      Fintype.sum_equiv (Equiv.piSplitAt i Y) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [Fintype.card_pi, ← Finset.mul_sum, hn]
end Trim
end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace Trim

def info (p : ℕ) (u : ℝ≥0∞) := ENNReal.ofReal (-Real.log u.toReal / Real.log p)
lemma repr_entropy {A : Type} (p : ℕ) (P : PMF A) :
    spirEntropy p P = ∑' a, P a * info p (P a) := by
  apply tsum_congr
  intro a
  unfold info
  rw [← ENNReal.ofReal_toReal (P.apply_ne_top a)]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  congr 1
  ring

lemma entropy_map {A B : Type} (P : PMF A) (f : A → B) {p : ℕ} (hp : 1 < p) :
    spirEntropy p (P.map f) ≤ spirEntropy p P := by
  classical
  rw [repr_entropy, repr_entropy]
  let c := fun b => info p (P.map f b)
  calc
    _ = ∑' b, (∑' a, if b = f a then P a else 0) * c b := by
      apply tsum_congr
      intro b
      exact congrArg (· * c b) (PMF.map_apply f P b)
    _ = ∑' a, P a * c (f a) := by
      simp_rw [← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro a
      rw [tsum_eq_single (f a)]
      · simp
      · intro b hb; simp [hb]
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro a
      by_cases h : P a = 0
      · simp [h]
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (Real.log_pos (by exact_mod_cast hp : (1:ℝ)<p)).le
      apply neg_le_neg
      apply Real.log_le_log (ENNReal.toReal_pos h (P.apply_ne_top a))
      apply ENNReal.toReal_mono ((P.map f).apply_ne_top _)
      rw [PMF.map_apply]
      exact le_trans (by simp : P a ≤ if f a = f a then P a else 0)
        (ENNReal.le_tsum (f := fun t => @ite ℝ≥0∞ (f a = f t) (Classical.propDecidable _) (P t) 0) a)

lemma row {r u M : ℝ} (N : ℕ) (hn : 2 ≤ N) (hm : 0 < M)
    (hr : 0 ≤ r) (hle : r ≤ u) (hu : u ≤ 1) :
    r * (Real.log M + N) ≤ M * r^N + ((N:ℝ)-1) * (u + -u * Real.log u) := by
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have hu0 := hr.trans hle
  have hu1 := Real.log_nonpos hu0 hu
  rcases hr.eq_or_lt with h | h
  · rw [← h,zero_mul,zero_pow (by omega : N ≠ 0),mul_zero,zero_add]
    exact mul_nonneg (by linarith) (add_nonneg hu0
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) hu1))
  have hu' := h.trans_le hle
  have h1 := Real.log_le_sub_one_of_pos (show 0 < M * r^(N-1) by positivity)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h1
  have h2 := Real.log_le_sub_one_of_pos (show 0 < u / r by positivity)
  rw [Real.log_div hu'.ne' h.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at h3
  have h4 : -r * Real.log r ≤ -u * Real.log u + u - r := by
    nlinarith only [h3,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) hu1]
  rw [show r^N = r^(N-1)*r by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ N)]]
  linarith only [mul_le_mul_of_nonneg_right h1 h.le,
    mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hn'.le)]

end Trim
end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace Trim
open Classical

lemma real_sum {B : Type} [Fintype B] (P : PMF B) : ∑ b, (P b).toReal = 1 := by
  have h := P.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun b _ => P.apply_ne_top b), h, ENNReal.toReal_one]

lemma real_log {B : Type} [Fintype B] (P : PMF ℕ) (f : ℕ → B)
    {p : ℕ} (hp : 1 < p) (hf : spirEntropy p P ≠ ⊤) :
    ∑ b, (-(P.map f b).toReal * Real.log (P.map f b).toReal) ≤
      (spirEntropy p P).toReal * Real.log p := by
  have hb := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp)
  have h := ENNReal.toReal_mono hf (entropy_map P f hp)
  unfold spirEntropy at h
  rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at h
  rw [← div_le_iff₀ hb, Finset.sum_div]
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro b _
  rw [ENNReal.toReal_ofReal']
  exact le_max_left _ _

variable {N : ℕ} {X : Type} [Fintype X] {Y : Fin N → Type} [∀ i, Fintype (Y i)]
def mass (P : PMF ℕ) (f : X → ℕ → Out Y) (x : X) (y : Out Y) :=
  (P.map (f x) y).toReal

def score (A : X → Out Y → ℝ) (Q : ∀ i, Y i → ℝ) (g : Out Y → X) :=
  ∑ x, (1 - err A g x - ∑ i, excess A Q x i)

/-- Simultaneous download and entropy bounds at a fixed private seed and a fixed
vector of unwanted messages. Q is allowed to depend on both, but must be the
same for all values of the desired message. -/
theorem slice [Nonempty X] (hN : 2 ≤ N) (P : PMF ℕ) (f : X → ℕ → Out Y)
    (Q : ∀ i, Y i → ℝ) (g : Out Y → X) (hq : ∀ i b, 0 ≤ Q i b)
    (hn : ∀ i, ∑ b, Q i b = 1) {p : ℕ} (hp : 1 < p) (hf : spirEntropy p P ≠ ⊤) :
    let M : ℝ := Fintype.card X
    let v := score (mass P f) Q g
    (∀ i : Fin N, v ≤ ∏ j : {j : Fin N // j ≠ i}, (Fintype.card (Y j) : ℝ)) ∧
    v * (Real.log M + N) ≤ M * (N + ((N:ℝ)-1) * (spirEntropy p P).toReal * Real.log p) := by
  let A := mass P f
  let M : ℝ := Fintype.card X
  let R := kept A Q g
  let H := (spirEntropy p P).toReal * Real.log p
  have hM : 1 ≤ M := by unfold M; exact_mod_cast (show 1 ≤ Fintype.card X from Fintype.card_pos)
  have hn' : 1 < (N:ℝ) := by exact_mod_cast hN
  have ha (x : X) (y : Out Y) : 0 ≤ A x y := ENNReal.toReal_nonneg
  have ht (x : X) : ∑ y, A x y = 1 := real_sum _
  have hv : score A Q g ≤ ∑ x, ∑ y, R x y :=
    Finset.sum_le_sum fun x _ => retained A Q g ha hq x (ht x)
  refine ⟨fun i => hv.trans (erased A Q g ha hq i (hn i)),?_⟩
  have hx (x : X) :
      (∑ y, R x y) * (Real.log M + N) ≤
      M * (∑ y, R x y ^ N) + ((N:ℝ)-1) * (1 + H) := by
    have hb (y : Out Y) : R x y * (Real.log M + N) ≤
        M * R x y ^ N + ((N:ℝ)-1) * (A x y + -A x y * Real.log (A x y)) := by
      obtain ⟨hr,hu,_⟩ := bounds A Q g ha hq x y
      apply row N hN (by linarith) hr hu
      simpa [A,mass] using ENNReal.toReal_mono ENNReal.one_ne_top ((P.map (f x)).coe_le_one y)
    rw [Finset.sum_mul]
    apply le_trans (Finset.sum_le_sum (fun y _ => hb y))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,ht]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (real_log P (f x) hp hf)) (by linarith))
  apply le_trans (mul_le_mul_of_nonneg_right hv
    (add_nonneg (Real.log_nonneg hM) (Nat.cast_nonneg N)))
  rw [Finset.sum_mul]
  apply le_trans (Finset.sum_le_sum (fun x _ => hx x))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
  have hc : (∑ x, ∑ y, R x y ^ N) ≤ 1 := collision A Q g ha hq (by omega) hn
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ M)) le_rfl)
  unfold H M
  exact le_of_eq (by ring)
end Trim
end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace Trim
open Classical
variable {m : SpirParameters} {L : ℕ}
abbrev DB (m : SpirParameters) (L : ℕ) := Messages m L
abbrev Obs (m : SpirParameters) (L : ℕ) := DB m L × ℕ × ℕ
abbrev View (m : SpirParameters) :=
  (Fin m.N → ℕ) × (Fin m.N → List (ZMod m.p)) × ℕ

lemma db_shift (b : SpirProtocol m L) (d : DB m L) :
    (dataLaw b).map (fun x => x.1 + d) = (dataLaw b).map Prod.fst := by
  have hu : (PMF.uniformOfFintype (DB m L)).map (Equiv.addRight d) =
      PMF.uniformOfFintype (DB m L) := by
    ext w
    rw [PMF.map_apply,tsum_eq_single ((Equiv.addRight d).symm w)]
    · simp
    · intro x hx
      exact if_neg (fun h => hx (by rw [h,Equiv.symm_apply_apply]))
  have hc {A B : Type} (p : PMF A) (x : B) :
      p.map (fun _ => x) = PMF.pure x := PMF.map_const _ _
  simp only [dataLaw,PMF.map_bind,PMF.map_comp,Function.comp_def,hc,PMF.bind_const,
    PMF.bind_pure]
  exact hu

def rest (j : Fin m.K) (w : DB m L) := fun i : {i // i ≠ j} => w i.val

lemma joint_shift (b : SpirProtocol m L) (hp : DatabasePrivate b) (j : Fin m.K)
    (d : DB m L) :
    (dataLaw b).map (fun x => (undesired j x + rest j d, userView b j x)) =
    (dataLaw b).map (fun x => (undesired j x, userView b j x)) := by
  let e := Equiv.addRight (rest j d)
  let F := Equiv.prodCongr e (Equiv.refl (View m))
  have hu : ((dataLaw b).map (undesired j)).map e = (dataLaw b).map (undesired j) := by
    rw [PMF.map_comp]
    have h := congrArg (fun p : PMF (DB m L) => p.map (rest j)) (db_shift b d)
    simp only [PMF.map_comp] at h
    exact h
  have perm {A : Type} (p : PMF A) (u : Equiv.Perm A) (x : A) :
      (p.map u) x = p (u.symm x) := by
    rw [PMF.map_apply,tsum_eq_single (u.symm x)]
    · simp
    · intro y hy; exact if_neg (fun h => hy (by rw [h,u.symm_apply_apply]))
  let J := (dataLaw b).map (fun x => (undesired j x,userView b j x))
  suffices J.map F = J by unfold J at this; rw [PMF.map_comp] at this; exact this
  ext ⟨u,v⟩
  rw [perm]
  change J (e.symm u,v) = J (u,v)
  unfold J
  rw [hp j,hp j,← perm _ e u,hu]

def guess (b : SpirProtocol m L) (j : Fin m.K) (v : View m) := b.decode j v.2.2 v.1 v.2.1

def approxDB (b : SpirProtocol m L) (j : Fin m.K) (x : Obs m L) :=
  Function.update x.1 j (guess b j (userView b j x))

lemma impute_shift (b : SpirProtocol m L) (hp : DatabasePrivate b) (j : Fin m.K)
    (d : DB m L) (hd : d j = 0) :
    (dataLaw b).map (fun x => (approxDB b j x + d, userView b j x)) =
    (dataLaw b).map (fun x => (approxDB b j x, userView b j x)) := by
  let obj := fun z : ((i : {i // i ≠ j}) → Message m L i.val) × View m =>
    ((Equiv.piSplitAt j (Message m L)).symm (guess b j z.2,z.1),z.2)
  have h := congrArg (fun p => PMF.map obj p) (joint_shift b hp j d)
  simp only [PMF.map_comp,Function.comp_def] at h
  apply Eq.trans _ (h.trans _)
  all_goals
    apply congrArg (fun F => (dataLaw b).map F)
    funext x
    refine Prod.ext ?_ rfl
    apply (Equiv.piSplitAt j (Message m L)).injective
    simp only [obj,Equiv.apply_symm_apply]
    apply Prod.ext
    · simp [Equiv.piSplitAt, approxDB, hd]
    · funext i
      simp [Equiv.piSplitAt, approxDB,undesired,rest,i.property]

def prob {A : Type} (p : PMF A) (E : A → Bool) := (p.map E true).toReal
lemma transfer {A : Type} (p : PMF A) (E F B : A → Bool)
    (h : ∀ a, B a = false → E a = F a) :
    prob p E ≤ prob p F + prob p B := by
  have hs : p.map E true ≤ p.map F true + p.map B true := by
    simp only [PMF.map_apply]
    rw [← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro a
    cases hb : B a
    · simp [h a hb]
    · simp
      split <;> simp
  unfold prob
  have hF := (p.map F).apply_ne_top true
  have hB := (p.map B).apply_ne_top true
  rw [← ENNReal.toReal_add hF hB]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hF,hB⟩) hs

def test (b : SpirProtocol m L) (k : Fin m.K) (i : Fin m.N)
    (T : DB m L → ℕ → List (ZMod m.p) → Bool) (x : Obs m L) :=
  T x.1 (b.query k x.2.1 i) (observedAnswer b k i x)

lemma move (b : SpirProtocol m L) (hp : UserPrivate b) (k j : Fin m.K) (i : Fin m.N)
    (T : DB m L → ℕ → List (ZMod m.p) → Bool) :
    prob (dataLaw b) (test b k i T) = prob (dataLaw b) (test b j i T) := by
  have h := congrArg (fun p => PMF.map (fun z => T z.2.2.1 z.1 z.2.1) p) (hp k j i)
  simp only [PMF.map_comp] at h
  exact congrArg (fun p : PMF Bool => (p true).toReal) h

/-- A test on the visible query and answer, together with the database, barely
changes if one translates the database argument in a direction that fixes
an alternate message j. The cost is twice the decoding error at j. -/
theorem shift_test (b : SpirProtocol m L) (hp : Private b) (k j : Fin m.K) (i : Fin m.N)
    (d : DB m L) (hd : d j = 0) (T : DB m L → ℕ → List (ZMod m.p) → Bool) :
    prob (dataLaw b) (test b k i T) ≤
    prob (dataLaw b) (test b k i (fun w => T (w+d))) + 2 * errorProbability b j := by
  rw [move b hp.1 k j i,move b hp.1 k j i]
  let B := fun x : Obs m L => decide (guess b j (userView b j x) ≠ x.1 j)
  let U := fun z : DB m L × View m => T z.1 (z.2.1 i) (z.2.2.1 i)
  let V := fun x : Obs m L => U (approxDB b j x, userView b j x)
  let W := fun x : Obs m L => U (approxDB b j x+d, userView b j x)
  have he : prob (dataLaw b) W = prob (dataLaw b) V := by
    have h := congrArg (fun p => PMF.map U p) (impute_shift b hp.2 j d hd)
    simp only [PMF.map_comp] at h
    exact congrArg (fun p : PMF Bool => (p true).toReal) h
  have heq (x : Obs m L) (hx : B x = false) : approxDB b j x = x.1 := by
    simp [B] at hx
    simp [approxDB,hx]
  have h1 := transfer (dataLaw b) (test b j i T) V B (by
    intro x hx; unfold V; rw [heq x hx]; rfl)
  have h2 := transfer (dataLaw b) W (test b j i (fun w => T (w+d))) B (by
    intro x hx; unfold W; rw [heq x hx]; rfl)
  have he' : prob (dataLaw b) B = errorProbability b j := by
    unfold prob errorProbability
    congr 3
  linarith only [he,he',h1,h2]
end Trim
end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace Trim
open Classical
variable {m : SpirParameters} {L : ℕ}

lemma mix {A B : Type} (p : PMF A) (s : PMF B) (E : A → B → Bool) :
    HasSum (fun a => (p a).toReal * prob s (E a))
      ((p.bind fun a => s.map (E a)) true).toReal := by
  let f := fun a => p a * (s.map (E a) true)
  have h : ∑' a, f a ≠ ⊤ := by
    unfold f
    rw [← PMF.bind_apply p (fun a => s.map (E a))]
    exact PMF.apply_ne_top _ _
  have h' := (ENNReal.summable_toReal h).hasSum
  unfold f at h'
  rw [← ENNReal.tsum_toReal_eq (fun a => ENNReal.mul_ne_top (p.apply_ne_top a)
    ((s.map (E a)).apply_ne_top true))] at h'
  rw [PMF.bind_apply]
  simpa only [ENNReal.toReal_mul,prob] using h'

def base (b : SpirProtocol m L) : PMF (DB m L × ℕ) :=
  (PMF.uniformOfFintype (DB m L)).bind fun w => b.userSeed.map fun h => (w,h)

lemma base_shift (b : SpirProtocol m L) (d : DB m L) :
    (base b).map (fun z => (z.1+d,z.2)) = base b := by
  let e := Equiv.addRight d
  have hu : (PMF.uniformOfFintype (DB m L)).map e = PMF.uniformOfFintype (DB m L) := by
    ext w
    rw [PMF.map_apply,tsum_eq_single (e.symm w)]
    · simp
    · intro x hx
      exact if_neg (fun h => hx (by rw [h,e.symm_apply_apply]))
  have h := congrArg (fun p : PMF (DB m L) =>
    p.bind fun w => b.userSeed.map fun t => (w,t)) hu
  simp only [PMF.bind_map] at h
  simp only [base, PMF.map_bind,PMF.map_comp]
  exact h

def localTest (b : SpirProtocol m L) (k : Fin m.K) (i : Fin m.N)
    (T : DB m L → ℕ → List (ZMod m.p) → Bool) (d : DB m L) (z : DB m L × ℕ) :=
  let c := b.query k z.2 i
  fun s => T z.1 c (b.answer i c (z.1+d) s)

lemma local_sum (b : SpirProtocol m L) (k : Fin m.K) (i : Fin m.N)
    (T : DB m L → ℕ → List (ZMod m.p) → Bool) (d : DB m L) :
    HasSum (fun z => (base b z).toReal * prob b.sharedSeed (localTest b k i T d z))
      (prob (dataLaw b) (test b k i (fun w => T (w-d)))) := by
  have h := mix (base b) b.sharedSeed (localTest b k i T d)
  let F := fun z : DB m L × ℕ => b.sharedSeed.map fun s =>
    test b k i (fun w => T (w-d)) (z.1,z.2,s)
  have he : ((base b).bind fun z => b.sharedSeed.map (localTest b k i T d z)) =
      (base b).bind F := by
    have hh := congrArg (fun p => PMF.bind p F) (base_shift b d)
    rw [PMF.bind_map] at hh
    simp only [Function.comp_def,F,test,observedAnswer,add_sub_cancel_right] at hh
    exact hh
  rw [he] at h
  unfold prob
  simp only [base,PMF.bind_bind,PMF.bind_map,Function.comp_def,F] at h
  simp only [dataLaw,PMF.map_bind,PMF.map_comp,Function.comp_def]
  exact h

theorem average_test (b : SpirProtocol m L) (hp : Private b) (k j : Fin m.K)
    (i : Fin m.N) (d : DB m L) (hd : d j = 0)
    (T : DB m L → ℕ → List (ZMod m.p) → Bool) :
    ∃ c : ℝ, c ≤ 2 * errorProbability b j ∧
      HasSum (fun z => (base b z).toReal *
        (prob b.sharedSeed (localTest b k i T 0 z) -
         prob b.sharedSeed (localTest b k i T d z))) c := by
  have h := shift_test b hp k j i (-d) (by simp [hd]) T
  have a := local_sum b k i T 0
  simp only [sub_zero] at a
  simp only [← sub_eq_add_neg] at h
  refine ⟨?_,?_,?_⟩
  · exact prob (dataLaw b) (test b k i T) -
      prob (dataLaw b) (test b k i (fun w => T (w-d)))
  · linarith
  · simp only [mul_sub]
    exact a.sub (local_sum b k i T d)

def detector {A : Type} (P Q : PMF A) (a : A) := decide ((Q a).toReal < (P a).toReal)
def variation {A : Type} [Fintype A] (P Q : PMF A) :=
  ∑ a, max ((P a).toReal - (Q a).toReal) 0

lemma advantage {A : Type} [Fintype A] (p : PMF ℕ) (f g : ℕ → A) :
    prob p (detector (p.map f) (p.map g) ∘ f) -
    prob p (detector (p.map f) (p.map g) ∘ g) =
    variation (p.map f) (p.map g) := by
  have expr (P : PMF A) (D : A → Bool) :
      prob P D = ∑ a, if true = D a then (P a).toReal else 0 := by
    unfold prob
    rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro x _
      split <;> simp_all
    · intro a _
      split
      · exact P.apply_ne_top _
      · simp
  unfold prob
  rw [← PMF.map_comp,← PMF.map_comp]
  change prob (p.map f) _ - prob (p.map g) _ = _
  rw [expr,expr,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (p.map g a).toReal < (p.map f a).toReal
  · simp [-PMF.map_apply,detector,h,max_eq_left (sub_nonneg.mpr h.le)]
  · simp [-PMF.map_apply,detector,h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

def law (b : SpirProtocol m L) (i : Fin m.N) {B : ℕ → Type}
    (pack : ∀ c, List (ZMod m.p) → B c) (w : DB m L) (c : ℕ) :=
  b.sharedSeed.map (fun s => pack c (b.answer i c w s))

/-- The average total variation distance between answer laws on two databases
differing by d is at most twice the decoding error of any request fixed by d.
The alphabet may depend on the query. The HasSum statement includes convergence. -/
theorem average_variation (b : SpirProtocol m L) (hp : Private b) (k j : Fin m.K)
    (i : Fin m.N) (d : DB m L) (hd : d j = 0)
    {B : ℕ → Type} [∀ c, Fintype (B c)] (pack : ∀ c, List (ZMod m.p) → B c) :
    ∃ r : ℝ, r ≤ 2 * errorProbability b j ∧
      HasSum (fun z => (base b z).toReal *
        variation (law b i pack z.1 (b.query k z.2 i))
          (law b i pack (z.1+d) (b.query k z.2 i))) r := by
  let T := fun w c y =>
    detector (law b i pack w c) (law b i pack (w+d) c) (pack c y)
  obtain ⟨r,hr,h⟩ := average_test b hp k j i d hd T
  refine ⟨r,hr,?_⟩
  apply Eq.mp _ h
  congr 1
  funext z
  apply congrArg ((base b z).toReal * ·)
  simp only [localTest,add_zero]
  let c := b.query k z.2 i
  exact advantage b.sharedSeed (fun s => pack c (b.answer i c z.1 s))
    (fun s => pack c (b.answer i c (z.1+d) s))

end Trim
end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace Trim
open Classical
variable {A I : Type} {P : PMF A} {F G : A → ℝ} {c d : ℝ}

def Upper (P : PMF A) (F : A → ℝ) (c : ℝ) :=
  ∃ r : ℝ, r ≤ c ∧ HasSum (fun a => (P a).toReal * F a) r

lemma Upper.add (h : Upper P F c) (h' : Upper P G d) :
    Upper P (fun a => F a + G a) (c+d) := by
  obtain ⟨x,hx,hs⟩ := h
  obtain ⟨y,hy,ht⟩ := h'
  refine ⟨x+y,add_le_add hx hy,?_⟩
  simp only [mul_add]
  exact hs.add ht

lemma Upper.sum [Fintype I] {f : I → A → ℝ} (h : ∀ i, Upper P (f i) c) :
    Upper P (fun a => ∑ i, f i a) (Fintype.card I * c) := by
  unfold Upper at h
  choose r hr hs using h
  refine ⟨∑ i, r i,?_,?_⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  · simp only [Finset.mul_sum]
    exact hasSum_sum (f := fun i a => (P a).toReal * f i a) (fun i _ => hs i)

lemma Upper.realize (h : Upper P F c) : ∃ a ∈ P.support, F a ≤ c := by
  obtain ⟨r,hr,hs⟩ := h
  have ht := (ENNReal.summable_toReal (show ∑' a, P a ≠ ⊤ by simp [P.tsum_coe])).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun a => P.apply_ne_top a),P.tsum_coe,ENNReal.toReal_one] at ht
  have hh := ht.mul_right c
  by_contra! hbad
  obtain ⟨a,ha⟩ := P.support_nonempty
  have hl (x : A) (hx : x ∈ P.support) : (P x).toReal * c < (P x).toReal * F x :=
    mul_lt_mul_of_pos_left (hbad x hx) (ENNReal.toReal_pos hx (P.apply_ne_top x))
  have he := hh.summable.tsum_lt_tsum (fun x => by
    by_cases hx : x ∈ P.support
    · exact (hl x hx).le
    · simp [(P.apply_eq_zero_iff x).mpr hx]) (hl a ha) hs.summable
  rw [hh.tsum_eq, hs.tsum_eq, one_mul] at he
  exact he.not_ge hr

variable {m : SpirParameters} {L : ℕ}
lemma rotate (b : SpirProtocol m L) (d : DB m L)
    {f : DB m L × ℕ → ℝ} (h : Upper (base b) f c) :
    Upper (base b) (fun z => f (z.1 + d,z.2)) c := by
  obtain ⟨r,hr,hs⟩ := h
  let e := Equiv.prodCongr (Equiv.addRight d) (Equiv.refl ℕ)
  have hfix : (base b).map e = base b := base_shift b d
  have he (z : DB m L × ℕ) : base b (e z) = base b z := by
    calc
      _ = (base b).map e (e z) := by rw [hfix]
      _ = _ := by
        rw [PMF.map_apply,tsum_eq_single z]
        · simp
        · intro y hy
          exact if_neg fun hy' => hy (e.injective hy'.symm)
  have hh := e.hasSum_iff.mpr hs
  simp only [Function.comp_def,he] at hh
  exact ⟨r,hr,hh⟩

def mistake (b : SpirProtocol m L) (k : Fin m.K) (z : DB m L × ℕ) :=
  prob b.sharedSeed fun s => decide (guess b k (userView b k (z.1,z.2,s)) ≠ z.1 k)

lemma mistake_upper (b : SpirProtocol m L) (k : Fin m.K) :
    Upper (base b) (mistake b k) (errorProbability b k) := by
  refine ⟨_,le_rfl,?_⟩
  have h := mix (base b) b.sharedSeed (fun z s =>
    decide (guess b k (userView b k (z.1,z.2,s)) ≠ z.1 k))
  simp only [base,PMF.bind_bind,PMF.bind_map,Function.comp_def] at h
  simp only [errorProbability,dataLaw,PMF.map_bind,PMF.map_comp,Function.comp_def]
  exact h

abbrev Alphabet (b : SpirProtocol m L) (i : Fin m.N) (q : ℕ) :=
  Fin (b.format i q) → ZMod m.p

def offset (k : Fin m.K) (x : Message m L k) : DB m L := Function.update 0 k x

def cost (b : SpirProtocol m L) (k : Fin m.K)
    (pack : ∀ i q, List (ZMod m.p) → Alphabet b i q)
    (x : Message m L k) (z : DB m L × ℕ) :=
  mistake b k (z.1 + offset k x,z.2) +
    ∑ i, variation (law b i (pack i) (z.1 + offset k x) (b.query k z.2 i))
      (law b i (pack i) z.1 (b.query k z.2 i))

lemma shifted_variation (b : SpirProtocol m L) (hp : Private b) (k j : Fin m.K)
    (d : DB m L) (hd : d j = 0) (i : Fin m.N)
    {B : ℕ → Type} [∀ q, Fintype (B q)] (pack : ∀ q, List (ZMod m.p) → B q) :
    Upper (base b) (fun z => variation (law b i pack (z.1+d) (b.query k z.2 i))
      (law b i pack z.1 (b.query k z.2 i))) (2 * errorProbability b j) := by
  have h := average_variation b hp k j i (-d) (by simp [hd]) pack
  let f := fun z : DB m L × ℕ => variation (law b i pack z.1 (b.query k z.2 i))
      (law b i pack (z.1 + -d) (b.query k z.2 i))
  have hh := rotate b d (f := f) (c := 2 * errorProbability b j) h
  simp only [f,add_neg_cancel_right] at hh
  exact hh

lemma Upper.servers {n : ℕ} {f : Fin n → A → ℝ} (h : ∀ i, Upper P (f i) c) :
    Upper P (fun a => ∑ i, f i a) (n * c) := by
  simpa only [Fintype.card_fin] using Upper.sum h

theorem select (b : SpirProtocol m L) (hp : Private b) (k j : Fin m.K) (hkj : j ≠ k)
    (pack : ∀ i q, List (ZMod m.p) → Alphabet b i q) :
    ∃ z ∈ (base b).support, (∑ x, cost b k pack x z) ≤
      Fintype.card (Message m L k) * (errorProbability b k + (m.N:ℝ) * (2 * errorProbability b j)) := by
  apply Upper.realize
  apply Upper.sum (f := cost b k pack)
  intro x
  apply Upper.add (rotate b (offset k x) (mistake_upper b k))
  exact Upper.servers (fun i => shifted_variation b hp k j (offset k x)
    (by simp [offset,hkj]) i (pack i))
end Trim
end

noncomputable section
open scoped ENNReal
open QAlgorithms.Papers.Independent.Next46.P14
namespace Trim
open Classical
variable {N : ℕ} {X : Type} {Y : Fin N → Type} [∀ i, Fintype (Y i)]

lemma real_push {A B : Type} [Fintype A] (p : PMF A) (f : A → B) (y : B) :
    (p.map f y).toReal = ∑ a, if y = f a then (p a).toReal else 0 := by
  rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro x _
    split <;> simp_all
  · intro a _
    split
    · exact p.apply_ne_top _
    · simp

lemma project (p : PMF ℕ) (f : X → ℕ → Out Y) (x : X) (i : Fin N) (b : Y i) :
    marginal (mass p f x) i b = (p.map (fun s => f x s i) b).toReal := by
  have h := real_push (p.map (f x)) (fun y => y i) b
  rw [PMF.map_comp] at h
  apply Eq.trans _ h.symm
  unfold marginal mass
  apply Finset.sum_congr rfl
  intro y _
  by_cases hq : y i = b
  · simp [hq]
  · simp [hq,Ne.symm hq]

lemma failure (p : PMF ℕ) (f : X → ℕ → Out Y) (g : Out Y → X) (x : X) :
    err (mass p f) g x = prob p (fun s => decide (g (f x s) ≠ x)) := by
  have h := real_push (p.map (f x)) (fun y => decide (g y ≠ x)) true
  rw [PMF.map_comp] at h
  apply Eq.trans _ h.symm
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : g y = x <;> simp [mass,hy]
def pack {p : ℕ} (n : ℕ) (a : List (ZMod p)) : Fin n → ZMod p :=
  fun i => a[i.val]?.getD 0

lemma pack_ok {p n : ℕ} (a : List (ZMod p)) (ha : a.length = n) :
    List.ofFn (pack n a) = a := by
  subst n
  have h : pack a.length a = a.get := by
    funext i
    simp [pack]
  rw [h, List.ofFn_get]

variable {m : SpirParameters} {L : ℕ}
def u (b : SpirProtocol m L) (k j : Fin m.K) : ℝ :=
  1 - (errorProbability b k + (m.N:ℝ) * (2 * errorProbability b j))

set_option maxHeartbeats 1400000 in
theorem selected_bounds (b : SpirProtocol m L) (hN : 2 ≤ m.N) (hp : Private b)
    (k j : Fin m.K) (hj : j ≠ k) (hf : spirEntropy m.p b.sharedSeed ≠ ⊤) :
    let M : ℝ := Fintype.card (Message m L k)
    (∃ d : Fin m.N → ℕ, (∑ i, d i) ≤ b.download ∧
      ∀ i : Fin m.N, M * u b k j ≤ (m.p:ℝ) ^ (∑ a : {a : Fin m.N // a ≠ i}, d a)) ∧
    u b k j * (Real.log M + m.N) ≤
      m.N + ((m.N:ℝ)-1) * (spirEntropy m.p b.sharedSeed).toReal * Real.log m.p := by
  let M : ℝ := Fintype.card (Message m L k)
  let P := b.sharedSeed
  let enc := fun i c => pack (p := m.p) (b.format i c)
  obtain ⟨⟨w,h⟩,hs,hcost⟩ := select b hp k j hj enc
  have hh : h ∈ b.userSeed.support := by
    rw [base,PMF.mem_support_bind_iff] at hs
    obtain ⟨v,_,hs⟩ := hs
    rw [PMF.mem_support_map_iff] at hs
    obtain ⟨t,ht,he⟩ := hs
    have eq : t = h := congrArg Prod.snd he
    rwa [← eq]
  let q := b.query k h
  let d := fun i => b.format i (q i)
  let Y := fun i => Fin (d i) → ZMod m.p
  let W := fun x : Message m L k => w + offset k x
  let f := fun (x : Message m L k) (s : ℕ) (i : Fin m.N) =>
    enc i (q i) (b.answer i (q i) (W x) s)
  let g := fun y : Out Y => b.decode k h q (fun i => List.ofFn (y i)) - w k
  let Q := fun i (a : Y i) => (law b i (enc i) w (q i) a).toReal
  have herr (x : Message m L k) : err (mass P f) g x = mistake b k (W x,h) := by
    rw [failure]
    unfold mistake
    apply congrArg (prob P)
    funext s
    have hout : (fun i => List.ofFn (f x s i)) =
        (fun i => observedAnswer b k i (W x,h,s)) := by
      funext i
      exact pack_ok _ (b.answer_length i (q i) (W x) s)
    have he : g (f x s) = guess b k (userView b k (W x,h,s)) - w k := by
      unfold g
      rw [hout]; rfl
    rw [he]
    apply decide_eq_decide.mpr
    simp only [ne_eq,sub_eq_iff_eq_add,W,Pi.add_apply,offset,Function.update_self]
    rw [add_comm x]
  have hex (x : Message m L k) (i : Fin m.N) :
      excess (mass P f) Q x i = variation
        (law b i (enc i) (W x) (q i)) (law b i (enc i) w (q i)) := by
    unfold excess
    simp only [project]
    rfl
  have hv : M * u b k j ≤ score (mass P f) Q g := by
    have he (x : Message m L k) :
        1 - err (mass P f) g x - ∑ i, excess (mass P f) Q x i =
        1 - cost b k enc x (w,h) := by
      simp only [herr,hex,sub_sub]
      rfl
    unfold score
    simp_rw [he]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold M u
    linarith only [hcost]
  obtain ⟨he,hr⟩ := slice hN P f Q g (fun _ _ => ENNReal.toReal_nonneg)
    (fun i => real_sum _) m.prime.one_lt hf
  constructor
  · refine ⟨d,b.download_bound k h hh,fun i => hv.trans ((he i).trans_eq ?_)⟩
    simp [d,ZMod.card,Finset.prod_pow_eq_pow_sum]
  · have hm : 1 ≤ M := by unfold M; exact_mod_cast (show 1 ≤ Fintype.card (Message m L k) from Fintype.card_pos)
    apply le_of_mul_le_mul_left _ (show 0 < M by linarith)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hv
      (add_nonneg (Real.log_nonneg hm) (Nat.cast_nonneg m.N))).trans hr
end Trim
end

noncomputable section
open scoped ENNReal Topology
open Filter QAlgorithms.Papers.Independent.Next46.P14
namespace Trim
variable {m : SpirParameters} {L : ℕ} {rho c : ℝ}

lemma normalized (b : SpirProtocol m L) (hN : 2 ≤ m.N) (hp : Private b)
    (k j : Fin m.K) (hj : j ≠ k) (hk : m.ell k = largestMultiplier m)
    (hrho : 0 ≤ rho) (hb : WithinBudget b rho) (hd : (b.download:ℝ) / L ≤ c)
    (hu : 1/2 ≤ u b k j) :
    let C := (largestMultiplier m : ℝ) * Real.log m.p
    (m.N:ℝ) * (C - Real.log 2 * (L:ℝ)⁻¹) ≤ (m.N-1:ℝ) * c * Real.log m.p ∧
    u b k j * (C + m.N * (L:ℝ)⁻¹) ≤ m.N * (L:ℝ)⁻¹ + (m.N-1:ℝ) * rho * C := by
  have hl : (0:ℝ) < L := by exact_mod_cast b.length_pos
  have hn : (1:ℝ) < m.N := by exact_mod_cast hN
  have hlog := Real.log_pos (show (1:ℝ) < m.p by exact_mod_cast m.prime.one_lt)
  unfold WithinBudget at hb
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have hB := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity),Nat.cast_mul] at hB
  have h := selected_bounds b hN hp k j hj hf
  have hcard : Fintype.card (Message m L k) = m.p ^ (largestMultiplier m * L) := by
    simp [Message,ZMod.card,hk]
  simp only [hcard,Nat.cast_pow,Real.log_pow,Nat.cast_mul] at h
  obtain ⟨⟨d,hd',he⟩,hr⟩ := h
  dsimp only
  constructor
  · have pp : (0:ℝ) < m.p := by exact_mod_cast m.prime.pos
    let C := (largestMultiplier m:ℝ)*Real.log m.p
    have per (i : Fin m.N) :
        C * L - Real.log 2 + (d i:ℝ) * Real.log m.p ≤
        ((∑ j, d j : ℕ):ℝ) * Real.log m.p := by
      have hh := Real.log_le_log (show (0:ℝ) < (m.p:ℝ)^(largestMultiplier m * L) * (1/2) by positivity)
        ((mul_le_mul_of_nonneg_left hu (by positivity)).trans (he i))
      rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by norm_num) (by norm_num),
          Real.log_one,Real.log_pow,Real.log_pow,Nat.cast_mul] at hh
      rw [Fintype.sum_eq_add_sum_compl i d, Finset.sum_subtype (p := fun j => j ≠ i)
        ({i}ᶜ : Finset (Fin m.N)) (by simp),Nat.cast_add]
      unfold C
      linarith only [hh]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => per i)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum] at hs
    have hx := (Nat.cast_le.mpr hd').trans ((div_le_iff₀ hl).mp hd)
    have hy := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
      (sub_nonneg.mpr hn.le)) hlog.le
    apply le_of_mul_le_mul_right _ hl
    rw [mul_assoc, sub_mul, mul_assoc (Real.log 2), inv_mul_cancel₀ hl.ne',mul_one]
    unfold C at hs
    linarith only [hs,hy]
  · have hy := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB
      (sub_nonneg.mpr hn.le)) hlog.le
    apply le_of_mul_le_mul_right _ hl
    rw [mul_assoc,add_mul, mul_assoc (m.N:ℝ), inv_mul_cancel₀ hl.ne',
        add_mul (_ * (L:ℝ)⁻¹),mul_assoc (m.N:ℝ),inv_mul_cancel₀ hl.ne']
    linarith only [hr,hy]

theorem necessary (hK : 2 ≤ m.K) (hN : 2 ≤ m.N) (hrho : 0 ≤ rho)
    (ha : CostAchievable m rho c) :
    1 / ((m.N:ℝ)-1) ≤ rho ∧ (largestMultiplier m:ℝ) * m.N / ((m.N:ℝ)-1) ≤ c := by
  let _ : Nontrivial (Fin m.K) := Fin.nontrivial_iff_two_le.mpr hK
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty m.ell
  obtain ⟨j,hj⟩ := exists_ne k
  obtain ⟨_,a,hb,hd⟩ := ha
  let C := (largestMultiplier m:ℝ) * Real.log m.p
  have hu : Tendsto (fun t => u (a.block t) k j) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((a.reliability k).add (((a.reliability j).const_mul (2:ℝ)).const_mul (m.N:ℝ)))
    simpa only [mul_zero, add_zero, sub_zero, u] using h
  have hl : Tendsto (fun t => (a.length t:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp a.grows).inv_tendsto_atTop
  have hev := hu.eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  have hns := fun t => normalized (a.block t) hN (a.privacy t) k j hj hk.symm hrho (hb t) (hd t)
  have h1 := le_of_tendsto
    (((tendsto_const_nhds (x := C)).sub (hl.const_mul (Real.log 2))).const_mul (m.N:ℝ))
    (b := ((m.N:ℝ)-1)*c*Real.log m.p) (hev.mono fun t ht => (hns t ht).1)
  have h2 := le_of_tendsto_of_tendsto
    (hu.mul ((tendsto_const_nhds (x := C)).add (hl.const_mul (m.N:ℝ))))
    ((hl.const_mul (m.N:ℝ)).add (tendsto_const_nhds (x := ((m.N:ℝ)-1)*rho*C)))
    (hev.mono fun t ht => (hns t ht).2)
  simp only [mul_zero,add_zero,zero_add,sub_zero,one_mul] at h1 h2
  have hn : (1:ℝ) < m.N := by exact_mod_cast hN
  have hlog := Real.log_pos (show (1:ℝ) < m.p by exact_mod_cast m.prime.one_lt)
  have hC : 0 < C := mul_pos (by exact_mod_cast Achieve.largest_pos m) hlog
  constructor
  · rw [div_le_iff₀ (sub_pos.mpr hn)]
    apply le_of_mul_le_mul_right _ hC
    linarith only [h2]
  · rw [div_le_iff₀ (sub_pos.mpr hn)]
    apply le_of_mul_le_mul_right _ hlog
    unfold C at h1
    linarith only [h1]
end Trim
theorem solution (m : SpirParameters) (hK : 2 ≤ m.K) (hN : 2 ≤ m.N)
    (rho : ℝ) (hrho : 0 ≤ rho) :
    spirCapacityRegion m rho =
      if 1 / ((m.N : ℝ) - 1) ≤ rho then
        {R | ∀ k, 0 ≤ R k ∧ R k ≤
          (m.ell k : ℝ) / (largestMultiplier m : ℝ) * (1 - 1 / (m.N : ℝ))}
      else {0} := by
  apply (SPIRCost.capacity_region_iff_download m hN rho).mpr
  split
  · next h =>
      apply le_antisymm
      · exact sInf_le ⟨_,Achieve.cost m hN rho h,rfl⟩
      · apply le_sInf
        rintro _ ⟨d,hd,rfl⟩
        exact ENNReal.ofReal_le_ofReal (Trim.necessary hK hN hrho hd).2
  · next h =>
      apply top_unique
      apply le_sInf
      rintro _ ⟨d,hd,rfl⟩
      exact (h (Trim.necessary hK hN hrho hd).1).elim

end
