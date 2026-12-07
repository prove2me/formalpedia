-- Prove2me | solution 1 for GOSNIZK.CircuitZK.one_query
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:17:15.722633+00:00
-- url     : https://prove2.me/submissions/5f1eb432-8da4-4547-b3da-f671fe72a35d

import Mathlib
import Definitions.hex_c9.hex_0c.Def_GOSNIZK_CircuitZK_Scheme
import Definitions.hex_ba.hex_bd.Def_GOSNIZK_CircuitZK_Protocol

set_option autoImplicit false

namespace GOSOQ
open scoped Classical
open GOSNIZK.CircuitZK

section
variable {α β : Type} [Fintype α] [Nonempty α]

lemma map_unif_apply (f : α → β) (b : β) :
    ((PMF.uniformOfFintype α).map f) b =
      (Nat.card {a // f a = b} : ENNReal) * (Fintype.card α : ENNReal)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 3
  ext x; simp [eq_comm]

lemma card_eq_of_map_eq {f g : α → β} (h : (PMF.uniformOfFintype α).map f = (PMF.uniformOfFintype α).map g)
    (b : β) : Nat.card {a // f a = b} = Nat.card {a // g a = b} := by
  have e := congrArg (fun μ : PMF β => μ b) h
  simp only [map_unif_apply] at e
  have hc : (Fintype.card α : ENNReal)⁻¹ ≠ 0 := by simp
  have hc' : (Fintype.card α : ENNReal)⁻¹ ≠ ⊤ := by simp
  rw [ENNReal.mul_left_inj hc hc'] at e
  exact_mod_cast e
end

/-- Product of coordinatewise equal laws. -/
lemma pi_map_eq {n : ℕ} {R C : Type} [Fintype R] [Nonempty R] (F G : Fin n → R → C)
    (h : ∀ i, (PMF.uniformOfFintype R).map (F i) = (PMF.uniformOfFintype R).map (G i)) :
    (PMF.uniformOfFintype (Fin n → R)).map (fun r i => F i (r i)) =
      (PMF.uniformOfFintype (Fin n → R)).map (fun r i => G i (r i)) := by
  ext c
  rw [map_unif_apply, map_unif_apply]
  congr 2
  have key : ∀ H : Fin n → R → C,
      Nat.card {r : Fin n → R // (fun i => H i (r i)) = c} = ∏ i, Nat.card {x // H i x = c i} := by
    intro H
    rw [← Nat.card_pi]
    apply Nat.card_congr
    refine (Equiv.subtypeEquivRight (fun r => ?_)).trans Equiv.subtypePiEquivPi
    exact funext_iff
  rw [key F, key G]
  congr 1; funext i
  exact card_eq_of_map_eq (h i) (c i)

variable {N : ℕ} {R C CK XK TK Rp Pf : Type} [AddCommGroup R] [CommGroup C]

lemma eval_pair [Fintype R] [Nonempty R] (S : Scheme N R C CK XK TK Rp Pf)
    (g : CK × TK → R → C) (ck : CK) (c : C) :
    (S.Khide.bind fun kt' => (PMF.uniformOfFintype R).map fun r => (kt'.1, g kt' r)) (ck, c) =
      ∑' kt', S.Khide kt' * (if kt'.1 = ck then ((PMF.uniformOfFintype R).map (g kt')) c else 0) := by
  rw [PMF.bind_apply]
  apply tsum_congr; intro kt'
  congr 1
  rw [PMF.map_apply, PMF.map_apply]
  split_ifs with hk
  · apply tsum_congr; intro r
    simp [Prod.ext_iff, hk]
  · simp only [Prod.ext_iff]
    apply ENNReal.tsum_eq_zero.mpr; intro r
    simp [Ne.symm hk]

lemma coord_law [Fintype R] [Nonempty R] (S : Scheme N R C CK XK TK Rp Pf)
    (hTO : S.PerfectTrapdoorOpening) (hTOI : S.PerfectTrapdoorOpeningIndist)
    (kt : CK × TK) (hkt : kt ∈ S.Khide.support) (m : ZMod N) :
    (PMF.uniformOfFintype R).map (fun r => S.com kt.1 0 r) =
      (PMF.uniformOfFintype R).map (fun r => S.com kt.1 m r) := by
  have E := congrArg (PMF.map (fun z : CK × R => (z.1, S.com z.1 m z.2))) (hTOI (fun _ => 0) (fun _ => m))
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at E
  ext c
  have E' := congrArg (fun μ : PMF (CK × C) => μ (kt.1, c)) E
  have L := eval_pair S (fun kt' r => S.com kt'.1 m (S.Topen kt'.2 0 r m)) kt.1 c
  have Rr := eval_pair S (fun kt' r => S.com kt'.1 m r) kt.1 c
  rw [L, Rr] at E'
  -- replace the trapdoor opened commitment on the support
  have L2 : ∀ kt' : CK × TK, S.Khide kt' * (if kt'.1 = kt.1 then
        ((PMF.uniformOfFintype R).map (fun r => S.com kt'.1 m (S.Topen kt'.2 0 r m))) c else 0) =
      S.Khide kt' * (if kt'.1 = kt.1 then ((PMF.uniformOfFintype R).map (fun r => S.com kt.1 0 r)) c else 0) := by
    intro kt'
    by_cases hs : kt' ∈ S.Khide.support
    · split_ifs with hk
      · have hf : (fun r => S.com kt'.1 m (S.Topen kt'.2 0 r m)) = (fun r => S.com kt.1 0 r) := by
          funext r; rw [hTO kt' hs 0 r m, hk]
        rw [hf]
      · rfl
    · rw [PMF.mem_support_iff, not_not] at hs
      simp [hs]
  have R2 : ∀ kt' : CK × TK, S.Khide kt' * (if kt'.1 = kt.1 then
        ((PMF.uniformOfFintype R).map (fun r => S.com kt'.1 m r)) c else 0) =
      S.Khide kt' * (if kt'.1 = kt.1 then ((PMF.uniformOfFintype R).map (fun r => S.com kt.1 m r)) c else 0) := by
    intro kt'
    split_ifs with hk
    · rw [hk]
    · rfl
  rw [tsum_congr L2, tsum_congr R2] at E'
  have fac : ∀ A : ENNReal, (∑' kt' : CK × TK, S.Khide kt' * (if kt'.1 = kt.1 then A else 0)) =
      (∑' kt' : CK × TK, if kt'.1 = kt.1 then S.Khide kt' else 0) * A := by
    intro A
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr; intro kt'
    split_ifs <;> simp
  rw [fac, fac] at E'
  have hM0 : (∑' kt' : CK × TK, if kt'.1 = kt.1 then S.Khide kt' else 0) ≠ 0 := by
    intro h0
    rw [ENNReal.tsum_eq_zero] at h0
    have := h0 kt
    simp only [if_true] at this
    exact (PMF.mem_support_iff _ _).mp hkt this
  have hMt : (∑' kt' : CK × TK, if kt'.1 = kt.1 then S.Khide kt' else 0) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (PMF.tsum_coe_ne_top S.Khide)
    apply ENNReal.tsum_le_tsum; intro kt'
    split_ifs <;> simp
  exact (ENNReal.mul_right_inj hM0 hMt).mp E'


lemma pair_map_eq {A B X Y : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f f' : A → X) (g g' : B → Y)
    (hf : (PMF.uniformOfFintype A).map f = (PMF.uniformOfFintype A).map f')
    (hg : (PMF.uniformOfFintype B).map g = (PMF.uniformOfFintype B).map g') :
    (PMF.uniformOfFintype (A × B)).map (fun x => (f x.1, g x.2)) =
      (PMF.uniformOfFintype (A × B)).map (fun x => (f' x.1, g' x.2)) := by
  ext ⟨c, d⟩
  rw [map_unif_apply, map_unif_apply]
  congr 2
  have key : ∀ (F : A → X) (G : B → Y), Nat.card {x : A × B // (F x.1, G x.2) = (c, d)} =
      Nat.card {a // F a = c} * Nat.card {b // G b = d} := by
    intro F G
    rw [← Nat.card_prod]
    apply Nat.card_congr
    refine (Equiv.subtypeEquivRight (fun x => ?_)).trans (Equiv.subtypeProdEquivProd)
    exact Prod.ext_iff
  rw [key, key, card_eq_of_map_eq hf, card_eq_of_map_eq hg]

lemma unif_prod {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    PMF.uniformOfFintype (A × B) =
      (PMF.uniformOfFintype A).bind (fun a => (PMF.uniformOfFintype B).map (fun b => (a, b))) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, if_true, Nat.cast_mul]
      rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
    · intro b' hb'; simp [Prod.ext_iff, Ne.symm hb']
  · intro a' ha'
    rw [PMF.map_apply]
    simp [Prod.ext_iff, Ne.symm ha']

variable {N : ℕ} {R C CK XK TK Rp Pf : Type} [AddCommGroup R] [CommGroup C]

theorem GOSW_wi {N : ℕ} {R C CK XK TK Rp Pf : Type} [AddCommGroup R] [CommGroup C]
    [Fintype Rp] [Nonempty Rp]
    (S : Scheme N R C CK XK TK Rp Pf) (hTO : S.PerfectTrapdoorOpening) (hWI : S.PerfectWI)
    (kt : CK × TK) (hkt : kt ∈ S.Khide.support) (m m' : ZMod N) (hm : m = 0 ∨ m = 1)
    (hm' : m' = 0 ∨ m' = 1) (r r' : R) (h : S.com kt.1 m r = S.com kt.1 m' r') :
    (PMF.uniformOfFintype Rp).map (S.P01 kt.1 m r) = (PMF.uniformOfFintype Rp).map (S.P01 kt.1 m' r') := by
  rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
  · -- both open to 0: go through a trapdoor 1-opening
    have h1 := hTO kt hkt 0 r 1
    have a := hWI kt hkt r _ h1.symm
    have b := hWI kt hkt r' _ (h.symm.trans h1.symm)
    rw [a, b]
  · exact hWI kt hkt r r' h
  · exact (hWI kt hkt r' r h.symm).symm
  · have h0 := hTO kt hkt 1 r 0
    have a := hWI kt hkt _ r h0
    have b := hWI kt hkt _ r' (h0.trans h)
    rw [← a, ← b]


section main
variable [Fintype R] [Nonempty R] [Fintype Rp] [Nonempty Rp]
variable (S : Scheme N R C CK XK TK Rp Pf) (ck : CK) {n : ℕ} (Γ : Circuit n)

/-- The proof law with fixed commitments and fixed openings, over the proof coins. -/
noncomputable def inner (c : Fin n → C) (mw : Fin n → ZMod N) (sw : Fin n → R)
    (mg : Fin Γ.gates.length → ZMod N) (sg : Fin Γ.gates.length → R) : PMF (Proof C Pf) :=
  (PMF.uniformOfFintype ((Fin n → Rp) × (Fin Γ.gates.length → Rp))).map fun ρ =>
    { coms := List.ofFn c
      wireProofs := List.ofFn fun i => S.P01 ck (mw i) (sw i) (ρ.1 i)
      gateProofs := List.ofFn fun g => S.P01 ck (mg g) (sg g) (ρ.2 g) }

lemma inner_congr (hTO : S.PerfectTrapdoorOpening) (hWI : S.PerfectWI)
    (tk : TK) (hkt : (ck, tk) ∈ S.Khide.support) (c : Fin n → C)
    (mw mw' : Fin n → ZMod N) (sw sw' : Fin n → R)
    (mg mg' : Fin Γ.gates.length → ZMod N) (sg sg' : Fin Γ.gates.length → R)
    (h01w : ∀ i, (mw i = 0 ∨ mw i = 1) ∧ (mw' i = 0 ∨ mw' i = 1))
    (h01g : ∀ g, (mg g = 0 ∨ mg g = 1) ∧ (mg' g = 0 ∨ mg' g = 1))
    (hw : ∀ i, S.com ck (mw i) (sw i) = S.com ck (mw' i) (sw' i))
    (hg : ∀ g, S.com ck (mg g) (sg g) = S.com ck (mg' g) (sg' g)) :
    inner S ck Γ c mw sw mg sg = inner S ck Γ c mw' sw' mg' sg' := by
  unfold inner
  have WI := fun m m' hm hm' r r' h => GOSW_wi S hTO hWI (ck, tk) hkt m m' hm hm' r r' h
  have hP := pair_map_eq
    (fun ρw : Fin n → Rp => fun i => S.P01 ck (mw i) (sw i) (ρw i))
    (fun ρw : Fin n → Rp => fun i => S.P01 ck (mw' i) (sw' i) (ρw i))
    (fun ρg : Fin Γ.gates.length → Rp => fun g => S.P01 ck (mg g) (sg g) (ρg g))
    (fun ρg : Fin Γ.gates.length → Rp => fun g => S.P01 ck (mg' g) (sg' g) (ρg g))
    (pi_map_eq _ _ (fun i => WI _ _ (h01w i).1 (h01w i).2 _ _ (hw i)))
    (pi_map_eq _ _ (fun g => WI _ _ (h01g g).1 (h01g g).2 _ _ (hg g)))
  have := congrArg (PMF.map (fun z : (Fin n → Pf) × (Fin Γ.gates.length → Pf) =>
    ({ coms := List.ofFn c, wireProofs := List.ofFn z.1, gateProofs := List.ofFn z.2 } : Proof C Pf))) hP
  simp only [PMF.map_comp, Function.comp_def] at this
  exact this

/-- Gate commitment via the homomorphic property. -/
lemma gate_hom (hhom : S.Homomorphic) (tk : TK) (hkt : (ck, tk) ∈ S.Khide.support)
    (m : Fin n → ZMod N) (s : Fin n → R) (i j k : Fin n) :
    S.com ck (m i + m j + 2 * m k - 2) (s i + s j + 2 • s k) =
      S.com ck (m i) (s i) * S.com ck (m j) (s j) * S.com ck (m k) (s k) ^ 2 * S.com ck (-2) 0 := by
  have H := hhom ck (Or.inr ⟨tk, hkt⟩)
  have e1 : m i + m j + 2 * m k - 2 = m i + (m j + (m k + (m k + -2))) := by ring
  have e2 : s i + s j + 2 • s k = s i + (s j + (s k + (s k + 0))) := by rw [two_nsmul]; abel
  rw [e1, e2, H, H, H, H, pow_two]
  simp only [mul_assoc]

noncomputable def chon (w : Fin n → Bool) (r : Fin n → R) : Fin n → C :=
  fun i => if i = Γ.out then S.com ck 1 0 else S.com ck (bit (w i)) (wireRand Γ r i)

noncomputable def csim (r : Fin n → R) : Fin n → C :=
  fun i => S.com ck (if i = Γ.out then 1 else 0) (wireRand Γ r i)

noncomputable def innerH (w : Fin n → Bool) (r : Fin n → R) : PMF (Proof C Pf) :=
  inner S ck Γ (chon S ck Γ w r) (fun i => bit (w i)) (wireRand Γ r)
    (fun g => bit (w (Γ.gates.get g).1) + bit (w (Γ.gates.get g).2.1) + 2 * bit (w (Γ.gates.get g).2.2) - 2)
    (fun g => wireRand Γ r (Γ.gates.get g).1 + wireRand Γ r (Γ.gates.get g).2.1 +
      2 • wireRand Γ r (Γ.gates.get g).2.2)

noncomputable def innerS (tk : TK) (r : Fin n → R) : PMF (Proof C Pf) :=
  inner S ck Γ (csim S ck Γ r) (fun i => if i = Γ.out then 1 else 0) (wireRand Γ r)
    (fun _ => 0)
    (fun g => S.Topen tk
      ((if (Γ.gates.get g).1 = Γ.out then 1 else 0) + (if (Γ.gates.get g).2.1 = Γ.out then 1 else 0) +
        2 * (if (Γ.gates.get g).2.2 = Γ.out then 1 else 0) - 2)
      (wireRand Γ r (Γ.gates.get g).1 + wireRand Γ r (Γ.gates.get g).2.1 +
        2 • wireRand Γ r (Γ.gates.get g).2.2) 0)

lemma prove_eq (w : Fin n → Bool) :
    prove S ck Γ w = (PMF.uniformOfFintype (Fin n → R)).bind (innerH S ck Γ w) := by
  unfold prove
  rw [unif_prod, PMF.map_bind]
  congr 1; funext r
  unfold innerH inner
  rw [PMF.map_comp]
  rfl

lemma simulate_eq (tk : TK) :
    simulate S ck tk Γ = (PMF.uniformOfFintype (Fin n → R)).bind (innerS S ck Γ tk) := by
  unfold simulate
  rw [unif_prod, PMF.map_bind]
  congr 1; funext r
  unfold innerS inner
  rw [PMF.map_comp]
  rfl

lemma wire01 (w : Fin n → Bool) (i : Fin n) : (bit (w i) : ZMod N) = 0 ∨ (bit (w i) : ZMod N) = 1 := by
  unfold bit; cases w i <;> simp

lemma sim01 (i : Fin n) : ((if i = Γ.out then 1 else 0 : ZMod N) = 0) ∨ (if i = Γ.out then 1 else 0 : ZMod N) = 1 := by
  split_ifs <;> simp

lemma gate01 (w : Fin n → Bool) (hw : Γ.Sat w) (g : Fin Γ.gates.length) :
    ((bit (w (Γ.gates.get g).1) : ZMod N) + bit (w (Γ.gates.get g).2.1) + 2 * bit (w (Γ.gates.get g).2.2) - 2) = 0 ∨
    ((bit (w (Γ.gates.get g).1) : ZMod N) + bit (w (Γ.gates.get g).2.1) + 2 * bit (w (Γ.gates.get g).2.2) - 2) = 1 := by
  have hk := hw.1 (Γ.gates.get g) (List.get_mem Γ.gates g)
  rw [hk]
  unfold bit
  cases w (Γ.gates.get g).1 <;> cases w (Γ.gates.get g).2.1 <;> simp <;> ring_nf <;> simp

lemma csim_wire (r : Fin n → R) (i : Fin n) :
    S.com ck (if i = Γ.out then 1 else 0) (wireRand Γ r i) = csim S ck Γ r i := rfl

lemma sim_gate (hTO : S.PerfectTrapdoorOpening) (hhom : S.Homomorphic) (tk : TK)
    (hkt : (ck, tk) ∈ S.Khide.support) (r : Fin n → R) (x : Fin n × Fin n × Fin n) :
    S.com ck 0 (S.Topen tk
      ((if x.1 = Γ.out then 1 else 0) + (if x.2.1 = Γ.out then 1 else 0) +
        2 * (if x.2.2 = Γ.out then 1 else 0) - 2)
      (wireRand Γ r x.1 + wireRand Γ r x.2.1 + 2 • wireRand Γ r x.2.2) 0) =
    csim S ck Γ r x.1 * csim S ck Γ r x.2.1 * csim S ck Γ r x.2.2 ^ 2 * S.com ck (-2) 0 := by
  rw [hTO (ck, tk) hkt]
  exact gate_hom S ck hhom tk hkt (fun i => if i = Γ.out then 1 else 0) (wireRand Γ r) x.1 x.2.1 x.2.2

lemma innerS_congr (hTO : S.PerfectTrapdoorOpening) (hWI : S.PerfectWI) (hhom : S.Homomorphic)
    (tk : TK) (hkt : (ck, tk) ∈ S.Khide.support) (r r' : Fin n → R)
    (h : csim S ck Γ r = csim S ck Γ r') : innerS S ck Γ tk r = innerS S ck Γ tk r' := by
  unfold innerS
  rw [← h]
  apply inner_congr S ck Γ hTO hWI tk hkt
  · intro i; exact ⟨sim01 Γ i, sim01 Γ i⟩
  · intro g; exact ⟨Or.inl rfl, Or.inl rfl⟩
  · intro i; rw [csim_wire, csim_wire, h]
  · intro g
    rw [sim_gate S ck Γ hTO hhom tk hkt r, sim_gate S ck Γ hTO hhom tk hkt r', h]

lemma honest_wire (w : Fin n → Bool) (hw : Γ.Sat w) (r : Fin n → R) (i : Fin n) :
    S.com ck (bit (w i)) (wireRand Γ r i) = chon S ck Γ w r i := by
  unfold chon wireRand
  by_cases hi : i = Γ.out
  · subst hi; simp [hw.2, bit]
  · simp [hi]

lemma innerH_eq (hTO : S.PerfectTrapdoorOpening) (hWI : S.PerfectWI) (hhom : S.Homomorphic)
    (tk : TK) (hkt : (ck, tk) ∈ S.Khide.support) (w : Fin n → Bool) (hw : Γ.Sat w)
    (r r' : Fin n → R) (h : csim S ck Γ r' = chon S ck Γ w r) :
    innerH S ck Γ w r = innerS S ck Γ tk r' := by
  unfold innerS innerH
  rw [h]
  apply inner_congr S ck Γ hTO hWI tk hkt
  · intro i; exact ⟨wire01 w i, sim01 Γ i⟩
  · intro g; exact ⟨gate01 Γ w hw g, Or.inl rfl⟩
  · intro i; rw [honest_wire S ck Γ w hw, csim_wire, h]
  · intro g
    rw [sim_gate S ck Γ hTO hhom tk hkt r', h,
      gate_hom S ck hhom tk hkt (fun i => bit (w i)) (wireRand Γ r)]
    simp only [honest_wire S ck Γ w hw]

lemma chon_range (hTO : S.PerfectTrapdoorOpening) (tk : TK) (hkt : (ck, tk) ∈ S.Khide.support)
    (w : Fin n → Bool) (r : Fin n → R) : ∃ r', csim S ck Γ r' = chon S ck Γ w r := by
  refine ⟨fun i => S.Topen tk (bit (w i)) (r i) 0, ?_⟩
  funext i
  unfold csim chon wireRand
  by_cases hi : i = Γ.out
  · simp [hi]
  · simp only [hi, if_false]
    exact hTO (ck, tk) hkt (bit (w i)) (r i) 0

theorem one_query_main (hTO : S.PerfectTrapdoorOpening) (hTOI : S.PerfectTrapdoorOpeningIndist)
    (hWI : S.PerfectWI) (hhom : S.Homomorphic)
    (tk : TK) (hkt : (ck, tk) ∈ S.Khide.support) (w : Fin n → Bool) (hw : Γ.Sat w) :
    prove S ck Γ w = simulate S ck tk Γ := by
  let K : (Fin n → C) → PMF (Proof C Pf) := fun c =>
    innerS S ck Γ tk (if h : ∃ r, csim S ck Γ r = c then h.choose else fun _ => 0)
  have hS : ∀ r, innerS S ck Γ tk r = K (csim S ck Γ r) := by
    intro r
    have he : ∃ r', csim S ck Γ r' = csim S ck Γ r := ⟨r, rfl⟩
    simp only [K, dif_pos he]
    exact innerS_congr S ck Γ hTO hWI hhom tk hkt _ _ he.choose_spec.symm
  have hH : ∀ r, innerH S ck Γ w r = K (chon S ck Γ w r) := by
    intro r
    have he := chon_range S ck Γ hTO tk hkt w r
    simp only [K, dif_pos he]
    exact innerH_eq S ck Γ hTO hWI hhom tk hkt w hw r _ he.choose_spec
  rw [prove_eq, simulate_eq]
  have e1 : (PMF.uniformOfFintype (Fin n → R)).bind (innerH S ck Γ w) =
      ((PMF.uniformOfFintype (Fin n → R)).map (chon S ck Γ w)).bind K := by
    rw [PMF.bind_map]; congr 1; funext r; exact hH r
  have e2 : (PMF.uniformOfFintype (Fin n → R)).bind (innerS S ck Γ tk) =
      ((PMF.uniformOfFintype (Fin n → R)).map (csim S ck Γ)).bind K := by
    rw [PMF.bind_map]; congr 1; funext r; exact hS r
  rw [e1, e2]
  congr 1
  have hc : chon S ck Γ w = fun r i =>
      (fun i x => if i = Γ.out then S.com ck 1 0 else S.com ck (bit (w i)) x) i (r i) := by
    funext r i; unfold chon wireRand; by_cases hi : i = Γ.out <;> simp [hi]
  have hs : csim S ck Γ = fun r i =>
      (fun i x => if i = Γ.out then S.com ck 1 0 else S.com ck 0 x) i (r i) := by
    funext r i; unfold csim wireRand; by_cases hi : i = Γ.out <;> simp [hi]
  rw [hc, hs]
  refine pi_map_eq (fun i x => if i = Γ.out then S.com ck 1 0 else S.com ck (bit (w i)) x)
    (fun i x => if i = Γ.out then S.com ck 1 0 else S.com ck 0 x) ?_
  intro i
  by_cases hi : i = Γ.out
  · simp only [hi, if_true]
  · simp only [hi, if_false]
    exact (coord_law S hTO hTOI (ck, tk) hkt (bit (w i))).symm

end main

end GOSOQ

open GOSNIZK.CircuitZK in
theorem solution {N : ℕ} {R C CK XK TK Rp Pf : Type} [AddCommGroup R] [CommGroup C]
    [Fintype R] [Nonempty R] [Fintype Rp] [Nonempty Rp] (hN : 4 ≤ N)
    (S : Scheme N R C CK XK TK Rp Pf) (hhom : S.Homomorphic) (hTO : S.PerfectTrapdoorOpening)
    (hTOI : S.PerfectTrapdoorOpeningIndist) (hWI : S.PerfectWI)
    (kt : CK × TK) (hkt : kt ∈ S.Khide.support) {n : ℕ} (Γ : Circuit n) (w : Fin n → Bool)
    (hw : Γ.Sat w) :
    prove S kt.1 Γ w = simulate S kt.1 kt.2 Γ :=
  GOSOQ.one_query_main S kt.1 Γ hTO hTOI hWI hhom kt.2 (by simpa using hkt) w hw
