-- Prove2me | solution 1 for GlobalTheory.LevelCompare.tmul_mem_hatSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:03:13.912053+00:00
-- url     : https://prove2.me/submissions/72afbfc2-4794-4e1d-98f7-6adfa58cd609

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.LevelCompare
theorem _root_.solution {n : ℕ} (hn : 0 < n) {𝔞 : Ideal (𝓞 E)} (h : (n : 𝓞 E) ∈ 𝔞) {a : D.La} :
    (1 : Zhat) ⊗ₜ[ℤ] a ∈ hatSub D 𝔞 ↔ a ∈ 𝔞 • (⊤ : Submodule (𝓞 E) D.La) := by
  refine ⟨fun ha => ?_, fun ha => Submodule.subset_span ⟨a, ha, rfl⟩⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  let Q := D.La ⧸ 𝔞 • (⊤ : Submodule (𝓞 E) D.La)
  have hQ : ∀ x : Q, n • x = 0 := fun x => by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Nat.cast_smul_eq_nsmul (𝓞 E), ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul h trivial
  letI : Module (ZMod n) Q := AddCommMonoid.zmodModule hQ
  letI : Module Zhat Q := Module.compHom Q (show Zhat →+* ZMod n from Zhat.red ⟨n, hn⟩)
  let q : Lhat D →ₗ[Zhat] Q :=
    LinearMap.liftBaseChange Zhat ((𝔞 • (⊤ : Submodule (𝓞 E) D.La)).mkQ.toAddMonoidHom.toIntLinearMap)
  have hq : ∀ b : D.La, q (1 ⊗ₜ b) = Submodule.Quotient.mk b := fun b => by simp [q]
  have : hatSub D 𝔞 ≤ LinearMap.ker q := Submodule.span_le.2 (by
    rintro _ ⟨b, hb, rfl⟩
    exact (hq b).trans ((Submodule.Quotient.mk_eq_zero _).2 hb))
  exact (Submodule.Quotient.mk_eq_zero _).1 ((hq a).symm.trans (this ha))
end GlobalTheory.LevelCompare
