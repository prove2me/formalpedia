-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P14.optimal_normalized_download
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T05:33:52.098521+00:00
-- url     : https://prove2.me/submissions/ecb94d8b-7366-437f-8c53-ab3614d36458

import Theorems.hex_90.hex_f7.Thm_QAlgorithms_Papers_Independent_Next46_P14_spir_capacityRegion
import Mathlib
/-
QAlgorithms.Papers.Independent.Next46.P14.optimal_normalized_download
787923b1-477c-46ac-a884-9b8cf3891d1f

Reduction to QAlgorithms.Papers.Independent.Next46.P14.spir_capacityRegion
for optimality. The construction and its attainment proofs are unconditional.

Let E be the largest multiplier and s a positive integer. Use length (N−1)s,
Es rows and E(N−1)s data positions. Pad each requested message by zeros.
Server zero supplies a baseline in each row. A uniform random function of
the database masks all queries. For a data server, translate the function
by the requested symbols assigned to its column. Each server evaluates its
function and adds the same uniform Es-vector. Row differences recover the
desired message. Translation preserves the query law. Replacing the masked
baseline by a fresh uniform vector simulates the full view given only the
requested message and independent user randomness. The entropy is Es and
the download is ENs. Taking s=1 gives the required finite witness. Letting
s grow gives an exactly reliable sequence at the claimed normalized cost.

For optimality, any achievable cost d is positive, since zero download
forces error at least one half. Removing a finite prefix gives positive
download throughout, so the vector with coordinates ell_k/d is achievable.
The imported region bound therefore forces d ≥ EN/(N−1).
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

noncomputable section
open scoped ENNReal Topology
open QAlgorithms.Papers.Independent.Next46.P14
theorem solution (m : SpirParameters) (hK : 2 ≤ m.K) (hN : 2 ≤ m.N)
    (rho : ℝ) (hrho : 1 / ((m.N : ℝ) - 1) ≤ rho) :
    let c : ℝ := (largestMultiplier m : ℝ) * (m.N : ℝ) / ((m.N : ℝ) - 1)
    minimumNormalizedDownload m rho = ENNReal.ofReal c ∧ CostAchievable m rho c ∧
    ∃ b : SpirProtocol m (m.N - 1), Private b ∧ ZeroError b ∧ WithinBudget b rho ∧
      b.download = largestMultiplier m * m.N ∧
      spirEntropy m.p b.sharedSeed = (largestMultiplier m : ℝ≥0∞) ∧
      (b.download : ℝ) / ((m.N - 1 : ℕ) : ℝ) = c ∧
      ∀ k, 0 < spirRate b k ∧ (m.ell k : ℝ) / spirRate b k = c := by
  have hn : (2:ℝ) ≤ m.N := by exact_mod_cast hN
  have hn' : 0 < (m.N:ℝ) - 1 := by linarith
  have hn0 : 0 < (m.N:ℝ) := by linarith
  have hr : 0 ≤ rho := le_trans (by positivity) hrho
  have hm := (SPIRCost.capacity_region_iff_download m hN rho).mp
    (spir_capacityRegion m hK hN rho hr)
  rw [if_pos hrho] at hm
  refine ⟨hm,Achieve.cost m hN rho hrho,?_⟩
  have hb := Achieve.block m hN rho hrho 1 (by decide)
  generalize hlength : (m.N - 1) * 1 = n at hb
  rw [mul_one] at hlength
  subst n
  simp only [mul_one] at hb
  obtain ⟨b,hp,hz,hw,hd,he⟩ := hb
  refine ⟨b,hp,hz,hw,hd,he,?_,?_⟩
  · rw [hd,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  · intro k
    have hj : 0 < (m.ell k : ℝ) := by exact_mod_cast m.ell_pos k
    have hu : 0 < (largestMultiplier m : ℝ) := by exact_mod_cast Achieve.largest_pos m
    unfold spirRate
    rw [hd,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
    exact ⟨by positivity,by field_simp⟩
end
