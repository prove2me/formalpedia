-- Prove2me | solution 1 for PositivityTheory.HtPt.Ge.frame_expand_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:53:17.90051+00:00
-- url     : https://prove2.me/submissions/5393c09c-da03-4771-b795-4dddf7f9dbfe

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_93.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoefMemDual
import Definitions.hex_18.hex_7d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FrameExpandLoc
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ba.hex_eb.Thm_PositivityTheory_HtPt_Ge_frame_expand
import Theorems.hex_ac.hex_ad.Thm_PositivityTheory_HtPt_Ge_locM_ev
import Theorems.hex_a8.hex_80.Thm_PositivityTheory_HtPt_Ge_loc_ev
import Theorems.hex_5f.hex_b4.Thm_PositivityTheory_HtPt_Ge_loc_of_mem
import Theorems.hex_32.hex_d6.Thm_PositivityTheory_HtPt_Ge_loc_of_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct Filter
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {B : Subalgebra o Ω} {u : Ω} {hu : u ∈ B}
  {E : Type} [Field E] [NumberField E] {c : E ≃+* E} {p R N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V]
namespace PositivityTheory.HtPt.Ge
theorem _root_.solution (hu0 : u ≠ 0) (D : HTChart B Ω c p R N V) {σ : E →+* Ω} {m j k : ℕ}
    {i : Module.Dual B (D.omHT (σ.comp c.toRingHom)) →ₗ[B] (Fin N → B)}
    {bW : Basis (Fin j) B (Module.Dual B (D.omHT (σ.comp c.toRingHom)))} {bM : Basis (Fin k) B (D.omHT σ)}
    {g : Matrix (Fin N) (Fin j ⊕ Fin k) B} (hex : D.ExactMod σ m i) (hg : D.IsFrame σ m i bW bM g)
    (x : Fin N → Ω) (hx : ∀ l, x l ∈ loc B u hu) (t : Fin k → Ω) (ht : ∀ a, t a ∈ loc B u hu)
    (y : V) (hy : y ∈ locM (D.omHT σ) u hu)
    (e : ∑ l, x l • eigProj D.ρΩ σ (D.h (Pi.single l 1)) = ∑ a, t a • (bM a : V) + ((p : Ω) ^ m) • y) :
    ∃ (s : Fin j → Ω) (z : Fin N → Ω), (∀ a, s a ∈ loc B u hu) ∧ (∀ l, z l ∈ loc B u hu) ∧
      ∀ l, x l = ∑ a, (g l (Sum.inl a) : Ω) * s a + ∑ a, (g l (Sum.inr a) : Ω) * t a + (p : Ω) ^ m * z l := by
  have hev : ∀ᶠ n : ℕ in atTop, (∀ l, u ^ n * x l ∈ B) ∧ (∀ a, u ^ n * t a ∈ B) ∧
      u ^ n • y ∈ D.omHT σ :=
    (Filter.eventually_all.2 fun l => loc_ev (hx l)).and
      ((Filter.eventually_all.2 fun a => loc_ev (ht a)).and (locM_ev hy))
  obtain ⟨n, hxn, htn, hyn⟩ := hev.exists
  have hun : u ^ n ≠ 0 := pow_ne_zero n hu0
  let X : Fin N → B := fun l => ⟨u ^ n * x l, hxn l⟩
  let T : Fin k → B := fun a => ⟨u ^ n * t a, htn a⟩
  have hq : D.q σ X = ∑ a, T a • (bM a : V) + ((p : B) ^ m) • (u ^ n • y) := by
    have e' := congrArg (fun v => u ^ n • v) e
    simp only [Finset.smul_sum, smul_add, smul_smul] at e'
    change ∑ l, (u ^ n * x l) • eigProj D.ρΩ σ (D.h (Pi.single l 1)) =
      ∑ a, (u ^ n * t a) • (bM a : V) + (((p : B) ^ m : B) : Ω) • (u ^ n • y)
    rw [e', smul_smul]
    congr 1
    push_cast
    rw [mul_comm]
  obtain ⟨s', z', hsz⟩ := frame_expand D hex hg X T (u ^ n • y) hyn hq
  have hmem : ∀ b : B, (u ^ n)⁻¹ * (b : Ω) ∈ loc B u hu := fun b =>
    loc_of_pow n (by rw [← mul_assoc, mul_inv_cancel₀ hun, one_mul]; exact loc_of_mem b.2)
  refine ⟨fun a => (u ^ n)⁻¹ * s' a, fun l => (u ^ n)⁻¹ * z' l, fun a => hmem _, fun l => hmem _, ?_⟩
  intro l
  have hl := congrArg (fun v : Fin N → B => ((v l : B) : Ω)) hsz
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, X, T] at hl
  push_cast at hl
  apply mul_left_cancel₀ hun
  rw [hl, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
  · refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · field_simp
end PositivityTheory.HtPt.Ge
