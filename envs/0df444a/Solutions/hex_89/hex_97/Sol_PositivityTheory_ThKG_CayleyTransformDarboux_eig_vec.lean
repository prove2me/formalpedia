-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.eig_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:41:17.314689+00:00
-- url     : https://prove2.me/submissions/92d8af16-486b-4832-8797-e73d65a49336

import Definitions.hex_80.hex_2c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_EmbeddingTransposeVectorZero
import Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
import Definitions.hex_1e.hex_f7.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ArchimedeanMultiplicityOneOf
import Theorems.hex_a2.hex_f6.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_piInf_incV
import Theorems.hex_22.hex_3b.Thm_P2M_PositivityTheory_ThKG_CayleyTransformDarboux_map_mulVec__16e13761b267
import Theorems.hex_5c.hex_f9.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_at_mulVec
import Theorems.hex_6a.hex_60.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_gen_vec
import Theorems.hex_40.hex_25.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_real_mulVec
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_71.hex_cb.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_eq_of_inf
import Theorems.hex_dc.hex_71.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_exp_eig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.RealLift PositivityTheory.ThKG.Loc
open FockH1Action (Mat Ix cPair)
open Formalism.BasicNotions.TH (upq Jm)
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {R S R₁ S₁ d d₁ : ℕ}
variable {B : Base F E} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {m : Emb R S R₁ S₁}
  {C : InfinitePlace F → Matrix (Fin d) (Ix R S) ℂ} {C₁ : InfinitePlace F → Matrix (Fin d₁) (Ix R₁ S₁) ℂ}
  {n n' : InfinitePlace F → ℂ}
namespace PositivityTheory.ThKG.CayleyTransformDarboux
theorem _root_.solution (hc : IsCMExt F E σ) {γ : Multiplicative ℝ →* UA σ W.J} (hγ : γ ∈ Lines σ W) {Y} (h : IsGen B.emb C γ Y) (s : ℝ)
    (x : Fin d → E) (k l : InfinitePlace F → ℂ) (v : Ix R S → ℂ) (hx : ∀ w, (fun i => (B.emb w).1 (x i)) = k w • C w *ᵥ v)
    (hY : ∀ w, Y w *ᵥ v = l w • v) (t : AE F E) (ht : t - 1 ∈ atI F E) (ht' : ∀ w, piInf (B.emb w) t = Complex.exp (s * l w)) :
    mat (γ (Multiplicative.ofAdd s)) *ᵥ incV F x = t • incV F x := by
  funext i
  refine eq_of_inf hc B.emb ?_ fun w => ?_
  · have := sub_mem (at_mulVec (hγ.2 (Multiplicative.ofAdd s)) (incV F x) i) (Ideal.mul_mem_right (incV F x i) _ ht)
    rwa [sub_mul, one_mul, sub_sub_sub_cancel_right] at this
  · have e := map_mulVec' (B.emb w) (mat (γ (Multiplicative.ofAdd s))) (incV F x)
    rw [piInf_incV, hx, Matrix.mulVec_smul, gen_vec h,
      exp_eig (c := s * l w) (by rw [real_mulVec, hY, smul_smul]), Matrix.mulVec_smul, smul_comm, ← hx] at e
    refine (congrFun e i).trans ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, ht']
    exact congrArg _ (congrFun (piInf_incV (B.emb w) x) i).symm
end PositivityTheory.ThKG.CayleyTransformDarboux
