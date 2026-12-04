-- Prove2me | solution 1 for PositivityTheory.ThKCT.genAniso_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:54:04.542319+00:00
-- url     : https://prove2.me/submissions/0fcedb84-c4b6-4d29-8ee0-7ae494fc993b

import Definitions.hex_a8.hex_71.Def_Development_WeilBound_ThetaLifts_SmallCones_HodgeTateFromSandwich
import Definitions.hex_48.hex_66.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeBasic
import Definitions.hex_64.hex_3d.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaKernelGeneralIdentity
import Definitions.hex_2c.hex_c2.Def_Development_WeilBound_ThetaLifts_SmallCones_GenAnisoOf
import Theorems.hex_fb.hex_18.Thm_PositivityTheory_ThKCT_dom_change
import Theorems.hex_02.hex_63.Thm_PositivityTheory_ThKCT_weil_bound
import Theorems.hex_6b.hex_34.Thm_PositivityTheory_ThKCT_zero_term
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d d₁ : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
namespace PositivityTheory.ThKCT
theorem _root_.solution (hK : CTKernel) (hF : CTFub) (hM : MixW) (hW : WeilConv) (hT : ThetaBasic) (hWi : Witt) (hG : GrpTop)
    (hE : EpsOf) : GenAniso := by
  intro F E _ _ _ _ _ σ B n d d₁ X W W₁ H' i₀ i₁ r s r' s' r₁ s₁ X' M M₁ hX hrs hH e he
  subst hX
  by_cases h0 : ∃ χX χW om om₁, IsPair B M χX χW om r s r' s' ∧ IsPair B M₁ χX χW om₁ r s r₁ s₁
  swap
  · exact ⟨1, one_ne_zero, fun χX χW om om₁ h1 h2 => absurd ⟨χX, χW, om, om₁, h1, h2⟩ h0⟩
  obtain ⟨_, _, _, _, q, q₁⟩ := h0
  obtain ⟨C₀, hC₀, h1, -⟩ := hK F E σ B n d d₁ X' W W₁ M M₁ H' i₀ i₁ hH q₁.good e he
  obtain ⟨c, hc0, hc⟩ := dom_change hG hE q.base q.herm q.good.haar q₁.good.haar q.good.dom q₁.good.dom
  refine ⟨C₀ * c, mul_ne_zero hC₀ hc0, fun χX χW om om₁ hp hp₁ Φ hΦ => ?_⟩
  obtain ⟨z1, z2⟩ := zero_term hM hT hp hp₁ hH he hc C₀ hΦ
  exact ⟨_, (hF F E σ B n d X' W M χX χW om r s r' s' hp d₁ W₁ H' i₀ i₁ hH Φ hΦ (weil_bound hW hp (Or.inr hrs) hΦ) _
    (h1 ((hWi F E σ B n X' r s hp.base hp.herm).1 hrs) χX χW om r s r' s' hp Φ hΦ)).2, z1, z2⟩
end PositivityTheory.ThKCT
