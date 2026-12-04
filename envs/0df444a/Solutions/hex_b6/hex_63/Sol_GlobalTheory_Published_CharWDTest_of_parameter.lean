-- Prove2me | solution 1 for GlobalTheory.Published.CharWDTest.of_parameter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:06:33.365987+00:00
-- url     : https://prove2.me/submissions/d6817b67-6c8a-4480-a999-ab7cd062770a

import Mathlib
import Definitions.hex_f4.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoldsFinite_b44be22535f24c65
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_27.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ExistsPrimeNotMem_160cf5b2e4b13dbf
import Theorems.hex_e3.hex_58.Thm_GlobalTheory_Published_CharWDTest_comp_eq
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_63.hex_9f.Thm_GlobalTheory_Published_ParamAboveModel_eq_loc
import Theorems.hex_69.hex_af.Thm_GlobalTheory_Published_ParamAboveModel_rhs_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne Polynomial TensorProduct Module
open GlobalTheory.Published.ParamAboveModel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CharWDTest
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.Published.CharWDTest
theorem _root_.solution (hL : LocalLanglandsGL) (H : HeckeLAdicParameterAbove) : AlgebraicCharacterWD := by
  intro E Ω _ _ _ _ _ l _ P AI hT ι art hart χ n μ hn hμ hLa w A h O _ _ _ Bw hj ξ hξ a ha
  obtain ⟨rc, hrc⟩ := (hL.1 E Ω A w h).exists
  obtain ⟨a', ha', hs, e⟩ := rhs_eq h hξ hrc
  rw [H E Ω l P AI hT ι art hart χ n μ hn hμ hLa w A h O Bw hj ξ hξ rc hrc, e]
  obtain rfl := eq_loc hξ
  congr 1
  exact comp_eq hart hn hξ ha' ha
end GlobalTheory.Published.CharWDTest
