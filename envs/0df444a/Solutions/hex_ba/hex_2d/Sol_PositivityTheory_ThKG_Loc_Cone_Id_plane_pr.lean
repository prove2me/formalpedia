-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.plane_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:28:36.418336+00:00
-- url     : https://prove2.me/submissions/de7cc83d-4321-4f27-98c4-92f5c79c284e

import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Definitions.hex_e1.hex_a8.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealB
import Theorems.hex_55.hex_32.Thm_PositivityTheory_ThKG_Loc_Cone_Id_Line_count_eq
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_ba.hex_15.Thm_GlobalTheory_AdelicU_splitPrime_under
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero
import Theorems.hex_b9.hex_bf.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cj_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.StdDual (codiff codiff_ne_zero)
variable (hσ : ∀ x, σ (σ x) = x)
namespace PositivityTheory.ThKG.Loc.Cone.Id
theorem _root_.solution {B : Base F E} (hc : IsCMExt F E σ) {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i j : ℕ} {D : FI E}
    (hD : D ≠ 0) (pD : Pr B.P D) (hb : ∀ v : B.P, IsSplitBasis (B.τ v) Y.L (Y.bas v)) (h : H.IsAdapted σ B Y Y₁ i j) (hi : i < n) (hj : j < n)
    (l : Line Y.L H.x H.𝔟 ∧ Line Y.L H.y (D * (cj hσ H.𝔟)⁻¹)) : Pr B.P H.𝔟 :=
  pr_of hc fun v => by
    refine ⟨l.1.count_eq (hb v) ⟨i, hi⟩ ((h.bas v _).1 rfl), ?_⟩
    have := l.2.count_eq (hb v) ⟨j, hj⟩ ((h.bas v _).2.1 rfl)
    rw [FractionalIdeal.count_mul _ _ hD (inv_ne_zero (cj_ne hσ l.1.ne)), FractionalIdeal.count_inv,
      pD _ (by rw [splitPrime_under]; exact v.2), ← count_bar hσ _ l.1.ne] at this
    omega
end PositivityTheory.ThKG.Loc.Cone.Id
