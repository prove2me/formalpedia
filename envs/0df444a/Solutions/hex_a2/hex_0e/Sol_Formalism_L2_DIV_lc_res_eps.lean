-- Prove2me | solution 1 for Formalism.L2.DIV.lc_res_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:12:25.477223+00:00
-- url     : https://prove2.me/submissions/e2ecaa1c-fa74-4ea4-b01a-c9c27a2d0251

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_cd.hex_49.Thm_Formalism_L2_DIV_resS_adS_eq_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_9d.hex_32.Thm_Formalism_UG_P_afsplitIE_tmul
import Theorems.hex_45.hex_27.Thm_Formalism_UG_P_afsplitI_mem_intAd
import Theorems.hex_37.hex_3b.Thm_Formalism_UG_P_afsplitI_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (PP : Pl E) (v : HeightOneSpectrum (𝓞 F))
    (hv : v.asIdeal = PP.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E))) : resS F PP (lc_eps E v) = 1 := by
  set a : intAd F := ⟨Formalism.UG.P.afsplitI v 1, Formalism.UG.P.afsplitI_mem_intAd v 1 (one_mem _)⟩ with ha
  have e : lc_eps E v = adS F E a := by
    apply Subtype.ext
    show Formalism.UG.P.afsplitEps E v = (1 : E) ⊗ₜ[F] (Formalism.UG.P.afsplitI v 1)
    rw [Formalism.UG.P.afsplitEps, Algebra.TensorProduct.one_def, Formalism.UG.P.afsplitIE_tmul]
  have h0 : resS F PP (adS F E (1 - a)) = 0 := by
    refine resS_adS_eq_zero PP v hv _ ?_
    have : (((1 - a : intAd F)) : Af F) v = 1 - Formalism.UG.P.afsplitI v 1 v := rfl
    rw [this, Formalism.UG.P.afsplitI_self, sub_self, map_zero]; exact zero_lt_one
  rw [map_sub, map_sub, map_one, map_one, sub_eq_zero] at h0
  rw [e]; exact h0.symm
end Formalism.L2.DIV
