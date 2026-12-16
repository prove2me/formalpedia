-- Prove2me | solution 1 for GlobalTheory.TwV.AwayLat.sup_smul_le_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:04.879754+00:00
-- url     : https://prove2.me/submissions/3096d630-50ae-4b27-8941-e2d413f4455f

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
import Theorems.hex_4c.hex_cd.Thm_GlobalTheory_TwV_AwayLat_localization_mono
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_d8.hex_98.Thm_Formalism_L2_DIV_localization_mono
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.TwV.AwayLat
theorem _root_.solution {W : Type} [AddCommGroup W] [Module (𝓞 E) W] (p : Ideal (𝓞 E)) [p.IsPrime]
    (I : Ideal (𝓞 E)) {A A' B B' : Submodule (𝓞 E) W} (hA : A ≤ Formalism.HermitianLatticesTheory.localization₂ p A') (hB : B ≤ Formalism.HermitianLatticesTheory.localization₂ p B') :
    A ⊔ I • B ≤ Formalism.HermitianLatticesTheory.localization₂ p (A' ⊔ I • B') := by
  refine sup_le (hA.trans (localization_mono p le_sup_left)) ?_
  refine Submodule.smul_le.2 fun r hr m hm => ?_
  obtain ⟨s, hs, hsm⟩ := hB hm
  refine ⟨s, hs, ?_⟩
  rw [smul_comm]
  exact Submodule.mem_sup_right (Submodule.smul_mem_smul hr hsm)
end GlobalTheory.TwV.AwayLat
