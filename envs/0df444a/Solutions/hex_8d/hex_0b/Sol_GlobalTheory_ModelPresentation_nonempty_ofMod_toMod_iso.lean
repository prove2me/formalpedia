-- Prove2me | solution 1 for GlobalTheory.ModelPresentation.nonempty_ofMod_toMod_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:37:11.683937+00:00
-- url     : https://prove2.me/submissions/1c95be41-fcd8-477e-9605-6d6f5f6af2e1

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyOfModToModIso
import Theorems.hex_56.hex_fa.Thm_GlobalTheory_ModelPresentation_exists_epi_twist_free
import Theorems.hex_7b.hex_9b.Thm_GlobalTheory_ModelPresentation_nonempty_cokernel_iso
import Theorems.hex_a6.hex_c5.Thm_GlobalTheory_ModelPresentation_isNoetherianRing_place
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_1b.hex_bc.Thm_GlobalTheory_ProjSpace_On_isLB
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Twist_isFiniteQC_twist
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory GlobalTheory.ModelPresentation
namespace GlobalTheory.ModelPresentation
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (Y : LocalSystem Xo p W) (i₀ : Idx H p), ∀ (Z : Mdl Y i₀) (F : Z.X.Modules) [GlobalTheory.QCoh.IsFiniteQC F], Nonempty ((Z.ofMod F).toMod ≅ F) := by
  intro E _ _ _ H Dw Xo p W hp hW Y i₀ Z F _
  have := isNoetherianRing_place Z.i.c W hp.ne_zero hW
  have : IsProper (PSpace.str (Z.i.c.V W) Z.n) := isProper_str _ _
  have : IsLocallyNoetherian Z.X :=
    LocallyOfFiniteType.isLocallyNoetherian (Z.I.subschemeι ≫ PSpace.str (Z.i.c.V W) Z.n)
  obtain ⟨a, m, φ, hφ⟩ := exists_epi_twist_free Z.I.subschemeι F
  have := GlobalTheory.Twist.isFiniteQC_twist (F := GlobalTheory.QCoh.freeModule Z.X (Fin m))
    (LB.isLB_pull (GlobalTheory.ProjSpace.On_isLB (Z.i.c.V W) Z.n (-(a : ℤ))) Z.I.subschemeι)
  obtain ⟨a', m', ψ, hψ⟩ := exists_epi_twist_free Z.I.subschemeι (kernel φ)
  have h : ∃ S : Z.Sh, Nonempty (S.toMod ≅ F) :=
    ⟨⟨a, m, a', m', ψ ≫ kernel.ι φ⟩, nonempty_cokernel_iso φ ψ⟩
  rw [Mdl.ofMod, dif_pos h]
  exact h.choose_spec
end GlobalTheory.ModelPresentation
