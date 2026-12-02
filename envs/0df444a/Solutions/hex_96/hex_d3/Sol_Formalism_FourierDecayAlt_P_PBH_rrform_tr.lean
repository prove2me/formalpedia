-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.rrform_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T14:30:08.636209+00:00
-- url     : https://prove2.me/submissions/f2b90598-e239-4824-ad8d-77928d0c2fd6

import Definitions.hex_fd.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableEmbeddingLevM
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Theorems.hex_a4.hex_50.Thm_Formalism_FourierDecayAlt_P_PBH_arel_RRw
import Theorems.hex_76.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBH_act_tr
import Theorems.hex_23.hex_43.Thm_Formalism_FourierDecayAlt_P_PBH_form_tr
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_ae.hex_bf.Thm_Formalism_FourierDecayAlt_P_PBH_qqi_rel
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {z z' : Fin (2 * ρ + k + 1) → ℂ} {π : Mx k (1 + ρ) → (Wp →L[ℂ] Wp)} {π' : Mx k (1 + ρ) → (Wq →L[ℂ] Wq)}
  {S : Type} [Fintype S] [DecidableEq S]
  {X : ActualOps k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') π π'}
  {Xs : ActualOps k ρ z z' (fun y => π (ιLev k 1 ρ y)) (fun y => π' (ιLev k 1 ρ y))}
  {L : R.LevelData (Pr (RadSp k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') π π')) (1 + ρ)}
  {st : Fr.Start (Pr (RadSp k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') π π'))}
  {Ls : R.LevelData (Pr (RadSp k ρ z z' (fun y => π (ιLev k 1 ρ y)) (fun y => π' (ιLev k 1 ρ y)))) ρ}
  {sts : Fr.Start (Pr (RadSp k ρ z z' (fun y => π (ιLev k 1 ρ y)) (fun y => π' (ιLev k 1 ρ y))))} {s : ℂ}
  {μ : Measure (Mt k (1 + ρ))} {μs : Measure (Mt k ρ)}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution {t : ℂ} (ht : t ≠ 0) (hz : inWb k ρ z) (hz' : inWb k ρ z')
    (hL : IsActualLevel X L) (hLs : IsActualLevel Xs Ls) (hst : ∀ Y, st.QQ Y = s • X.QQ Y)
    (hsts : ∀ Y, sts.QQ Y = s • Xs.QQ Y) (hmap : μs.map (B2.levM k ρ) = μ) (w : List (Wd.Letter ℂ S))
    (x y : Wd.Ix S → RadSp k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') π π')
    (c : Fin (1 + ρ) → ℂ) (hc : c ⟨0, by omega⟩ = t) (c₀ : Fin ρ → ℂ) :
    P5.RRform L st μ 1 w x y c =
      P5.RRform Ls sts μs 0 w (fun a => trL ht z z' π π' (x a)) (fun a => trL ht z z' π π' (y a)) c₀ := by
  unfold P5.RRform
  rw [form_tr ht hmap _ _ c hc c₀]
  congr 1
  funext a
  exact act_tr (arel_RRw (fun Y => qqi_rel ht hz hz' hL hLs hst hsts Y) w) x a
end Formalism.FourierDecayAlt.P.PBH
