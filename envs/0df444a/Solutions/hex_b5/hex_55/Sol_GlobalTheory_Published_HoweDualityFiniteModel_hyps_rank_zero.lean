-- Prove2me | solution 1 for GlobalTheory.Published.HoweDualityFiniteModel.hyps_rank_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:49.151488+00:00
-- url     : https://prove2.me/submissions/3a043366-7a88-40b0-82bc-d9230561e40f

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_87.hex_51.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclRankZeroRight
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c
import Theorems.hex_8a.hex_9c.Thm_GlobalTheory_Published_HoweDualityFiniteModel_weilB_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.HoweDualityFiniteModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.Published.HoweDualityFiniteModel
theorem _root_.solution (X : Spc F E 0) (W : Spc F E d) (hd : Even d) (ψ : AddChar (AF F) ℂ) :
    ∃ (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W),
      ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χX 0 ∧
      ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range χW d ∧ IsHecke F E χX ∧ IsHecke F E χW ∧
      M.IsWeil ψ χX χW om := by
  refine ⟨⟨GlobalTheory.WeilM.SiegelModel.darbZero _ _ _ _, fun _ => 0, 0, ∅⟩, 1, 1, 1, fun a => by rw [pow_zero, ite_self]; rfl, fun a => by rw [hd.neg_one_pow, ite_self]; rfl,
    ⟨continuous_const, fun _ => rfl⟩, ⟨continuous_const, fun _ => rfl⟩, weilB_one ψ _,
    ⟨GlobalTheory.WeilM.SiegelModel.darbZero _ _ _ _, fun _ => Subsingleton.elim _ _, weilB_one ψ _⟩, fun l _ φ _ => continuous_const (y := l φ)⟩
end GlobalTheory.Published.HoweDualityFiniteModel
