-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeParam.comm_on_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:47:18.846093+00:00
-- url     : https://prove2.me/submissions/461735cd-de6f-43dc-b5f7-485d67afa823

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Theorems.hex_38.hex_cf.Thm_GlobalTheory_Pst_kur_algHom_ext
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.BridgeParam
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Pst.BridgeParam
theorem _root_.solution (g h : GQ l) (c : ↥(MaximalUnramifiedExtension l)) : g (h c) = h (g c) := by
  have : ((g * h : GQ l) : Om l →ₐ[ℚ_[l]] Om l).comp (MaximalUnramifiedExtension l).val =
      ((h * g : GQ l) : Om l →ₐ[ℚ_[l]] Om l).comp (MaximalUnramifiedExtension l).val := by
    refine kur_algHom_ext fun c m h0 _ hc => ?_
    have hc' : (c : Om l) ^ m = 1 := congrArg Subtype.val hc
    have hfin : IsOfFinOrder (c : Om l) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, h0, hc'⟩
    have : NeZero (orderOf (c : Om l)) := ⟨hfin.orderOf_pos.ne'⟩
    have hp := IsPrimitiveRoot.orderOf (c : Om l)
    obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one (ξ := g c) (by rw [← map_pow, pow_orderOf_eq_one, map_one])
    obtain ⟨j, -, hj⟩ := hp.eq_pow_of_pow_eq_one (ξ := h c) (by rw [← map_pow, pow_orderOf_eq_one, map_one])
    show g (h c) = h (g c)
    rw [← hi, ← hj, map_pow, map_pow, ← hi, ← hj, ← pow_mul, ← pow_mul, mul_comm]
  exact AlgHom.congr_fun this c
end GlobalTheory.Pst.BridgeParam
