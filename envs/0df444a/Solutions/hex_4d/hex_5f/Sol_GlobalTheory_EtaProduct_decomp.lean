-- Prove2me | solution 1 for GlobalTheory.EtaProduct.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:29:28.487385+00:00
-- url     : https://prove2.me/submissions/272e389c-9db5-4ac5-a554-0cdf1008243a

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
import Theorems.hex_0b.hex_10.Thm_GlobalTheory_EtaProduct_proj_three
import Theorems.hex_86.hex_db.Thm_GlobalTheory_EtaProduct_eta_inf
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_10.hex_32.Thm_GlobalTheory_InertTrivial_proj_val
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_80.hex_de.Thm_GlobalTheory_SplitScalar_finPart_realIdem
import Theorems.hex_4f.hex_6a.Thm_GlobalTheory_SplitScalar_infPart_realIdem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.EtaProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.JoinChr
open GlobalTheory.WeilParts GlobalTheory.RatAut GlobalTheory.SplitScalar GlobalTheory.InertTrivial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.EtaProduct
theorem _root_.solution {η : (AE D)ˣ →* Circle} (hη : IsEtaTilde D η) {ε : AE D} (hε : IsHalfIdem D ε)
    {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} (hθ : IsInfFam θ) (t : (AE D)ˣ) :
    (η t : ℂ) = (η (proj _ (half_facts hε).1 t) : ℂ) * (inertChar η hε t : ℂ) *
      ∏ τ, θ τ (infPart D (t : AE D)) / (‖θ τ (infPart D (t : AE D))‖ : ℂ) := by
  have h2 := (half_facts hε).2.1
  have e0 := congrArg η (proj_three h2 (half_facts hε).1 (half_facts hε).2.2.1 (inert_idem hε) t)
  rw [η.map_mul, η.map_mul] at e0
  have hi : infPart D (proj _ h2 t : (AE D)ˣ) = infPart D t := by
    rw [proj_val, RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one, infPart_realIdem, one_mul, sub_self,
      add_zero]
  have hf : finPart D (proj _ h2 t : (AE D)ˣ) = 1 := by
    rw [proj_val, RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one, finPart_realIdem, zero_mul, sub_zero,
      zero_add]
  have e2 := eta_inf hη.2.2.2 hθ _ hf
  rw [hi] at e2
  exact (congrArg (fun z : Circle => (z : ℂ)) e0).trans
    ((Circle.coe_mul _ _).trans (congrArg₂ (· * ·) (Circle.coe_mul _ _) e2))
end GlobalTheory.EtaProduct
