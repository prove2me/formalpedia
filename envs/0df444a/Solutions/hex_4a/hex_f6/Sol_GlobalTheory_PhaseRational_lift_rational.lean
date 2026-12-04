-- Prove2me | solution 1 for GlobalTheory.PhaseRational.lift_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:28:41.479081+00:00
-- url     : https://prove2.me/submissions/56b63e8b-a629-48b0-975a-de6e1bf57c93

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SecBCAndCuspBC
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Theorems.hex_b9.hex_b9.Thm_GlobalTheory_PhaseRational_eq_of_out
import Theorems.hex_af.hex_d5.Thm_GlobalTheory_PhaseRational_mult_leftInv
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_PhaseRational_adel_muPin_leftInv
import Theorems.hex_b9.hex_cd.Thm_GlobalTheory_PhaseRational_row_baseChange
import Theorems.hex_ba.hex_8a.Thm_GlobalTheory_PhaseRational_placed_of_pins
import Theorems.hex_b1.hex_ef.Thm_Formalism_L2_PjFree_cusp_le_sec
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.PhaseRational
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {C : Core D} [Algebra C.Q.c.F D.what₂.LL] {R : RealDat D A C.Q.c.F} {i : Fin D.R.m} {Tp : Type} {tup : Tp → T0}
  (O : OMDat C R i Tp tup) (κ : WeightFamilies.Wt D ((i : ℕ) + 1))
namespace GlobalTheory.PhaseRational
theorem _root_.solution (v₀ : (R.MW i (sg0 D A)).Vec) (cc : (C.U ((i : ℕ) + 1) O.s0).Comp → ℂ) (ph : ℂ)
    {ι : (C.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)}
    {x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ}
    (hF : O.c'.F = D.what₂.embLL.toRatAlgHom.fieldRange) (hpins : O.Pins κ v₀ ι x₀)
    (hlaws : LawsM C) (hn : κ.n = D.R.nV) (hmem : R.thP_thF_mem)
    (hequiv : O.EquivAt κ cc) (hid : IdentityAt O κ cc ph) (t : Tp) (t₀ : T0) (ht : tup t = t₀)
    (x : A.fam.amb.FL i t₀) :
    ∃ (n : ℕ) (a : Fin n → D.what₂.LL) (f : Fin n → C.cuspA ((i : ℕ) + 1) (wtA κ) κ.n), ∀ h,
      ph * R.thF i t₀ (jVx R i t₀ x) v₀ h =
        ∑ k, D.what₂.embLL (a k) * ((lieFac (C.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA κ) : ℂ) * O.phi cc (f k : C.R ((i : ℕ) + 1)) h) := by
  revert x
  refine ht.rec fun x => ?_
  have hrk : (Vc D i).rank = κ.n := (D.sp.V_rank _ (Nat.le_add_left _ _) i.2).trans hn.symm
  refine (placed_of_pins (hpins.tuple t) x).elim fun y hy => ?_
  refine (row_baseChange O.hle (C.U ((i : ℕ) + 1)) (inC O.c') (Wc D i) O.dict O.mu
    (xiR D) (wtA κ) O.lev2 hpins.act.1 hid t y hy.1).elim fun z h => h.elim fun ze h => h.elim fun m h => h.elim fun as h =>
      h.elim fun fs h => h.1.elim fun ze' hze' => (hpins.lift.lev z).elim fun kz hkz => ?_
  have hz : ∀ k, actLev C.Q.c O.lev2 z (fs k) ∈ C.cuspA ((i : ℕ) + 1) (wtA κ) κ.n := fun k =>
    (hequiv z kz hkz.1 (fs k) (hrk ▸ h.2.1 k)).1
  have has : ∀ k, ∃ b : D.what₂.LL, D.what₂.embLL b = inC O.c' (as k) := fun k => hF.le (as k).2
  refine ⟨m, fun k => ze' * (has k).choose, fun k => ⟨_, hz k⟩, ?_⟩
  refine eq_of_out (V := Wc D i) (fun γ hγ g => ?_) (fun γ hγ g => ?_) fun q => ?_
  · exact congrArg (ph * ·) (mult_leftInv (hmem i (tup t) _) v₀ γ hγ g)
  · refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (congrArg (_ * ·) ?_)
    exact adel_muPin_leftInv hlaws ⟨Nat.le_add_left _ _, i.2⟩ (σ := O.s0) C.good_σ₀ O.hV cc (dom_wtA κ)
      (cusp_le_sec _ _ _ _ _ (hz k)) γ hγ g
  · refine (congrArg (ph * ·) (hy.2 q)).symm.trans ((h.2.2 q).trans ?_)
    refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
    exact (congrArg₂ (· * ·) hze' (has k).choose_spec).symm.trans (map_mul D.what₂.embLL _ _).symm
end GlobalTheory.PhaseRational
