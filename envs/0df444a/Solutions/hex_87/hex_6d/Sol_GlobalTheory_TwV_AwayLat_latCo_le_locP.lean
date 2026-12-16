-- Prove2me | solution 1 for GlobalTheory.TwV.AwayLat.latCo_le_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:59:01.156711+00:00
-- url     : https://prove2.me/submissions/33e1144f-4a3d-443d-90e7-13bcfef6cd67

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemLocLatIffOfFrame
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_3f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsTer
import Definitions.hex_00.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointDecorationAgreeBelow
import Theorems.hex_4e.hex_9e.Thm_GlobalTheory_TwV_AwayLat_sup_smul_le_locP
import Theorems.hex_94.hex_9b.Thm_GlobalTheory_TwV_AwayLat_map_le_locP
import Theorems.hex_09.hex_50.Thm_GlobalTheory_TwV_AwayLat_dualSet_le_locP
import Theorems.hex_cf.hex_13.Thm_GlobalTheory_TwV_AwayLat_globLat_le_localization_globLat
import Theorems.hex_44.hex_90.Thm_P2M_GlobalTheory_TwV_AwayLat_latAd_eq__bae9a2d614f4
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.AwayLat
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {N : ℕ}
namespace GlobalTheory.TwV.AwayLat
theorem _root_.solution (sp : Spaces R F E) (J : Matrix (Fin N) (Fin N) E) (co : GL (Fin N) E) (a : 𝓞 E)
    (Lb : Submodule (𝓞 E) (Fin N → E)) (hf : Module.Finite (𝓞 E) Lb) (hs : Submodule.span E (Lb : Set (Fin N → E)) = ⊤)
    (y y₁ : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (Q Qc : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 F))
    (hQ : v.asIdeal = Q.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E))) (hQc : v.asIdeal = Qc.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)))
    (e : 𝓞 E ≃+* 𝓞 E) (he : ∀ t : 𝓞 E, (sp.cm.sig : E →+* E) (algebraMap (𝓞 E) E t) = algebraMap (𝓞 E) E (e t))
    (hI : ∀ t, t ∉ Qc.asIdeal → e t ∉ Q.asIdeal)
    (hy : Formalism.UG.bc (Formalism.UG.prV (E := E) v) y₁ = Formalism.UG.bc (Formalism.UG.prV (E := E) v) y) :
    latCo sp J co a y₁ Lb ≤ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (latCo sp J co a y Lb) := by
  have hfin : Module.Finite (𝓞 E) (Formalism.UG.CS.globLat y Lb) :=
    Module.Finite.iff_fg.2 (Formalism.UG.P.global_lattice_isLattice_holds F E (Fin N) Lb hf hs y).fg
  unfold latCo mvL
  refine map_le_locP Q.asIdeal (toLE co) ?_
  unfold compan
  rw [latAd_eq', latAd_eq']
  refine sup_smul_le_locP Q.asIdeal _ (globLat_le_localization_globLat Lb hf hs y₁ y Q v hQ hy.symm) ?_
  exact Submodule.span_le.2 (dualSet_le_locP _ e he J hfin Q.asIdeal Qc.asIdeal hI (globLat_le_localization_globLat Lb hf hs y y₁ Qc v hQc hy))
end GlobalTheory.TwV.AwayLat
