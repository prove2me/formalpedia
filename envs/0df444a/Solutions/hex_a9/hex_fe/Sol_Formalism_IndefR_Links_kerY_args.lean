-- Prove2me | solution 1 for Formalism.IndefR.Links.kerY_args
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:27:51.7014+00:00
-- url     : https://prove2.me/submissions/016305a4-12c1-4387-ada7-f2fdcdd4710b

import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Theorems.hex_bb.hex_7f.Thm_Formalism_IndefR_Links_exists_cond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
namespace Formalism.IndefR.Links
theorem _root_.solution (hW : WeilExistsFull D) (hV : VacExistsO D) (hS : StepVecExists D) (hPt : PtStable D) (hC : CartanOK D)
    (hD : SelfDualOK D) (hT : Formalism.IndefR.Fin.VecThetaSD D) (hF : SeedFacts D A Ks F) (R : RealDat D A Ks) (h : R.Pre1 F) :
    ∃ ωY ωX vac vacX vY vX, (R.upd3 ωY ωX vac vacX vY vX R.ItY R.ItX R.ioY R.ioX R.Th).KerY := by
  obtain ⟨hsp, hid⟩ := hF R h.1
  have hm : D.R.m - 1 < D.R.m := Nat.sub_lt (lt_of_lt_of_le two_pos D.R.two_le_m) one_pos
  have sd : ∀ j, j < D.R.m → IsSelfDualC (Yc D j) (R.ΛY j) ∧ IsFrame (R.βY j) (R.ΛY j) := fun j hj => by
    obtain ⟨c, hc⟩ := h.1.lev.βY j hj
    exact ⟨hD _ _ _ _ hc, hc.1⟩
  have sdX : IsSelfDualC D.sp.X' R.ΛX ∧ IsFrame R.βX R.ΛX := by
    obtain ⟨c, hc⟩ := h.1.lev.βX
    exact ⟨hD _ _ _ _ hc, hc.1⟩
  choose ωY hωY using fun t k => exists_cond (1 : GA D (Yc D k) × GA D (Yc D (k + 1)) →* Module.End ℂ (WO (Yc D k) (Yc D (k + 1)) → ℂ))
    fun hk : k + 1 < D.R.m => hW R.ψ _ _ _ _ h.1.std ((hsp t).1 k hk).1 ((hsp t).1 k hk).2.1 ((hsp t).1 k hk).2.2.1 ((hsp t).1 k hk).2.2.2
  choose ωX hωX using fun t => hW R.ψ (Yc D (D.R.m - 1)) D.sp.X' _ _ h.1.std (hsp t).2.1.1 (hsp t).2.1.2.1 (hsp t).2.1.2.2.1
    (hsp t).2.1.2.2.2
  choose vac hvac using fun k => exists_cond (0 : WO (Yc D k) (Yc D (k + 1)) → ℂ) fun hk : k + 1 < D.R.m =>
    hV R.ψ R.θ h.1.std h.1.inf (Yc D k) (Yc D (k + 1)) (cart (R.MY k)) (cart (R.MY (k + 1))) (D.sp.Y_sig _) (D.sp.Y_sig _)
      (hC.1 _ _ _ (D.sp.Y_sig _)) (hC.1 _ _ _ (D.sp.Y_sig _)) (R.ΛY k) (R.ΛY (k + 1)) (sd k (by omega)).1 (sd (k + 1) hk).1
  obtain ⟨vacX, hvacX⟩ := hV R.ψ R.θ h.1.std h.1.inf (Yc D (D.R.m - 1)) D.sp.X' (cart (R.MY (D.R.m - 1))) (cart R.MX)
    (D.sp.Y_sig _) D.sp.X'_sig (hC.1 _ _ _ (D.sp.Y_sig _)) (hC.1 _ _ _ D.sp.X'_sig) (R.ΛY (D.R.m - 1)) R.ΛX (sd _ hm).1 sdX.1
  choose vY hvY using fun t k => exists_cond (0 : WO (Yc D k) (Yc D (k + 1)) → ℂ) fun hk : k + 1 < D.R.m =>
    hS R.ψ R.θ (Yc D k) (Yc D (k + 1)) (cart (R.MY k)) (cart (R.MY (k + 1))) (R.ΛY k) (R.ΛY (k + 1)) (R.βY k) (R.βY (k + 1))
      (R.datYt t k R.triv) (R.chi (k + 1)) (R.Q t) (R.xiR t) (sd k (by omega)).1 (sd (k + 1) hk).1 (sd k (by omega)).2 (sd (k + 1) hk).2
      (hid t).1 (hid t).2 (vac k) (hvac k hk)
  choose vX hvX using fun t =>
    hS R.ψ R.θ (Yc D (D.R.m - 1)) D.sp.X' (cart (R.MY (D.R.m - 1))) (cart R.MX) (R.ΛY (D.R.m - 1)) R.ΛX (R.βY (D.R.m - 1)) R.βX
      (R.datYt t (D.R.m - 1) R.triv) (R.chi D.R.m) (R.Q t) (R.xiR t) (sd _ hm).1 sdX.1 (sd _ hm).2 sdX.2 (hid t).1
      (hid t).2 vacX hvacX
  exact ⟨ωY, ωX, vac, vacX, vY, vX, ⟨hωY, hωX⟩, hvY, hvX,
    fun t k hk P => hPt R.ψ R.θ h.1.std h.1.inf _ _ _ _ _ _ _ P (hT.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sd k (by omega)).1 (sd (k + 1) hk).1
      (sd k (by omega)).2 (sd (k + 1) hk).2 (hvY t k hk)),
    fun t P => hPt R.ψ R.θ h.1.std h.1.inf _ _ _ _ _ _ _ P (hT.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sd _ hm).1 sdX.1 (sd _ hm).2 sdX.2
      (hvX t))⟩
end Formalism.IndefR.Links
