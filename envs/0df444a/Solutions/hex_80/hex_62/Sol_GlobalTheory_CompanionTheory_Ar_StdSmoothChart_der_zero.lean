-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.StdSmoothChart.der_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:12.593807+00:00
-- url     : https://prove2.me/submissions/d26fe865-f625-4072-b4c9-22cd28e7ce29

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
import Theorems.hex_e4.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_der_eq_dirDeriv
import Theorems.hex_ea.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_algebraMap_relation
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R A ι σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
theorem _root_.solution [Fintype ι] (P : Algebra.SubmersivePresentation R A ι σ) (χ : A →+* ℂ)
    (ψ : R →+* ℂ) (x : ι → ℂ) (hψ : χ.comp (algebraMap R A) = ψ)
    (hx : (fun i => χ (P.val i)) = x) {g : ℕ} (t : Fin g → A) (T : Fin g → MvPolynomial ι R)
    (hT : ∀ c, algebraMap P.Ring A (T c) = t c)
    (F : (ι → ℂ) →L[ℂ] (σ ⊕ Fin g → ℂ))
    (hF : ∀ v j, F v j = dirDeriv ψ x v (Sum.elim P.relation T j))
    (hinj : ∀ v, F v = 0 → v = 0)
    (D : A →+ ℂ) (h0 : ∀ r, D (algebraMap R A r) = 0)
    (hL : ∀ x y, D (x * y) = χ x * D y + χ y * D x) (ht : ∀ c, D (t c) = 0) : D = 0 := by
  subst hψ hx
  have hv := hinj (fun i => D (P.val i)) (funext fun j => by
    rw [hF, ← der_eq_dirDeriv P χ D h0 hL]
    rcases j with j | c
    · simp [algebraMap_relation]
    · simp [hT, ht])
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨p, rfl⟩ := P.algebraMap_surjective a
  rw [der_eq_dirDeriv P χ D h0 hL, hv]
  simp [dirDeriv]
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart
