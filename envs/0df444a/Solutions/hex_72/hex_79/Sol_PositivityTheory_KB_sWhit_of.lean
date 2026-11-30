-- Prove2me | solution 1 for PositivityTheory.KB.sWhit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:47:51.148688+00:00
-- url     : https://prove2.me/submissions/8269202d-9f36-4de6-8fcd-2fc230a7546e

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_c7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_BfDep
import Definitions.hex_19.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_EvEqLc
import Definitions.hex_f5.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_ExtDerivDelG
import Definitions.hex_a8.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_ExtDerivCongrNhds
import Definitions.hex_40.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_AltSmulRightComp
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere
import Definitions.hex_cc.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_ActHomApply
import Theorems.hex_dc.hex_37.Thm_PositivityTheory_KB_WhittakerCocycle_actHom_inv
import Theorems.hex_ab.hex_50.Thm_PositivityTheory_KB_WhittakerCocycle_hyp_of
import Theorems.hex_b1.hex_06.Thm_PositivityTheory_KB_WhittakerCocycle_intS_smul
import Theorems.hex_f0.hex_ec.Thm_PositivityTheory_KB_WhittakerCocycle_smul_comp
import Theorems.hex_c2.hex_60.Thm_PositivityTheory_KB_WhittakerCocycle_finv_of
import Theorems.hex_23.hex_63.Thm_PositivityTheory_KB_WhittakerCocycle_intS_eq
import Theorems.hex_d3.hex_10.Thm_P2M_PositivityTheory_KB_WhittakerCocycle_fderiv_psi__b3aa6f7e4744
import Theorems.hex_dd.hex_07.Thm_P2M_PositivityTheory_KB_WhittakerCocycle_intS__congr_d76d003ef880
import Theorems.hex_bb.hex_53.Thm_PositivityTheory_KB_WhittakerCocycle_actL_scal
import Theorems.hex_66.hex_31.Thm_PositivityTheory_KB_WhittakerCocycle_eta_top
import Theorems.hex_3b.hex_0f.Thm_PositivityTheory_KB_WhittakerCocycle_pBound
import Theorems.hex_ef.hex_ae.Thm_PositivityTheory_KB_WhittakerCocycle_pClosed
import Theorems.hex_0b.hex_63.Thm_PositivityTheory_KB_WhittakerCocycle_pCoc
import Theorems.hex_3e.hex_72.Thm_PositivityTheory_KB_WhittakerCocycle_pComp
import Theorems.hex_b5.hex_33.Thm_PositivityTheory_KB_WhittakerCocycle_pDep
import Theorems.hex_23.hex_43.Thm_PositivityTheory_KB_WhittakerCocycle_pEquiv
import Theorems.hex_0e.hex_22.Thm_PositivityTheory_KB_WhittakerCocycle_pEv
import Theorems.hex_53.hex_bc.Thm_PositivityTheory_KB_WhittakerCocycle_pHom
import Theorems.hex_44.hex_24.Thm_PositivityTheory_KB_WhittakerCocycle_pLoc
import Theorems.hex_c1.hex_64.Thm_PositivityTheory_KB_WhittakerCocycle_pSmooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB
open WhittakerCocycle
namespace PositivityTheory.KB
theorem _root_.solution (_hEv : SEv) (hSt : SStokes) : SWhit := by
  intro L _ _ N k Ht P hHt hHt0 c hc hdc
  have H := hyp_of P
  have hoc : Coc c := ⟨fun g y => by simpa using hc g y, fun y => by simpa [dC] using congrFun hdc y⟩
  have hL := pLoc (Pos L N) (actHom L N) P.φ
  have hSm := pSmooth _ _ _ hL
  have hCl := pClosed _ _ _ hSm
  have hD := pDep (actHom L N) P.φ
  have hH := pHom _ _ _ hL
  have hC := pCoc _ _ _ hH hSm hCl
  have hE := pEquiv _ _ _ hL hSm
  have hStk : Stk (Pos L N) := fun q ω hω y hy => hSt (HS L N) (Pos L N) H.isOpen H.convex q ω hω y hy
  obtain ⟨s, hs, b, hbi, hcb⟩ := pComp hH hSm hD hC hE H hStk k c hoc (one L N).1 (one L N).2
  have hs1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hη : ContDiffOn ℝ (⊤ : ℕ∞) (eta (actHom L N) P.φ c (k + 1) fun _ => 1) (Pos L N) :=
    (hSm H k c (k + 1) _).1
  refine ⟨s • eta (actHom L N) P.φ c (k + 1) (fun _ => 1), ⟨hη.continuousOn.const_smul s, ?_⟩, ?_, ?_, ?_, ?_⟩
  ·
    funext y
    show dC (intS (s • eta (actHom L N) P.φ c (k + 1) fun _ => 1)) (fun j => (y j).1) = 0
    have hcd : ContDiffOn ℝ 1 (s • eta (actHom L N) P.φ c (k + 1) fun _ => 1) (Pos L N) :=
      (hη.const_smul s).of_le (by exact_mod_cast le_top)
    rw [hSt (HS L N) (Pos L N) H.isOpen H.convex (k + 1) (s • eta (actHom L N) P.φ c (k + 1) fun _ => 1)
      hcd _ (fun j => (y j).2)]
    have e : intS (extDeriv (s • eta (actHom L N) P.φ c (k + 1) fun _ => 1)) (fun j => (y j).1) =
        intS' (fun _ => 0) (fun j => (y j).1) :=
      intS'_congr H.convex (fun x hx => by
        show extDeriv (s • eta (actHom L N) P.φ c (k + 1) fun _ => 1) x = 0
        rw [extDeriv_smul, hCl H k c (k + 1) _ x hx, smul_zero]) (fun j => (y j).2)
    rw [e]
    simp [intS']
  ·
    intro γ h hh
    have e1 := (hE H k c hoc.inv (actHom L N γ) γ⁻¹ (fun h hh => H.mapsTo γ h hh) (fun γ' h _ => by
      simp only [WhittakerCocycle.psi, _root_.mul_inv_rev, inv_inv, map_mul, ContinuousLinearMap.mul_apply]) (k + 1)
      (fun _ => 1) h hh).1
    have e2 := eta_top H hD hC c hoc (fun _ => γ⁻¹ * 1) (fun _ => 1) h hh
    exact finv_of s _ (actHom L N γ) h (e1.trans e2)
  ·
    intro s' hs' h hh
    obtain ⟨r, hr, hrh⟩ := actL_scal (N := N) s' hs'
    have e1 := (hE H k c hoc.inv (actL (scal L N s')) 1 (fun h hh => actL_pos _ hh) (fun γ h hh => by
      simp only [WhittakerCocycle.psi, one_mul]
      rw [hrh, map_smul]
      exact P.homog r hr _ (H.mapsTo _ _ hh)) (k + 1) (fun _ => 1) h hh).1
    simp only [mul_one] at e1
    exact finv_of s _ (actL (scal L N s')) h e1
  ·
    intro z hz
    have hbInv : Inv (MonoidHom.id (Gm L N)) b := fun g y => by simpa using hbi g y
    have key : ev (MonoidHom.id (Gm L N)) c 1 z =
        ev (MonoidHom.id (Gm L N)) (fun g => s * intS' (eta (actHom L N) P.φ c (k + 1) fun _ => 1)
          (fun l => actHom L N (g l) (one L N).1)) 1 z + ev (MonoidHom.id (Gm L N)) (dC b) 1 z := by
      unfold ev
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun g _ => ?_
      rw [hcb, mul_add]
      rfl
    rw [key, pEv b hbInv z hz, add_zero]
    unfold ev
    refine Finsupp.sum_congr fun g _ => ?_
    congr 1
    show intS (s • eta (actHom L N) P.φ c (k + 1) fun _ => 1) _ = _
    rw [intS_smul]
    beta_reduce
    rw [intS_eq]
    congr 2
    funext l
    simp only [MonoidHom.id_apply, smul_eq_mul, mul_one]
    rfl
  ·
    obtain ⟨Cφ, hCφ⟩ := P.deriv
    obtain ⟨C0, hC0⟩ := pBound _ _ _ hL hSm hCl hC hD H _ P.overlap (fun γ h hh hm hh' => ⟨h, hh, by
      have e : (emb L N γ)⁻¹ • h = ⟨actHom L N γ⁻¹ h, hm⟩ := Subtype.ext (actHom_inv γ h).symm
      rw [e]
      exact hh'⟩) P.bdd k c hoc
    refine ⟨C0 * max Cφ 0 ^ (k + 1), fun x => ?_⟩
    have hx : actL x (one L N).1 ∈ Pos L N := actL_pos x (one L N).2
    have hM : 0 ≤ max Cφ 0 * Ht x := mul_nonneg (le_max_right _ _) (hHt0 x)
    have hder : ∀ γ, ‖(fderiv ℝ (WhittakerCocycle.psi (actHom L N) P.φ γ) (actL x (one L N).1)).comp (actL x)‖ ≤
        max Cφ 0 * Ht x := by
      intro γ
      have hBp : actHom L N γ⁻¹ (actL x (one L N).1) ∈ Pos L N := H.mapsTo _ _ hx
      rw [fderiv_psi' H γ hBp, ContinuousLinearMap.comp_assoc]
      have e1 : actHom L N γ⁻¹ (actL x (one L N).1) = actL (emb L N γ⁻¹ * x) (one L N).1 := by
        rw [actL_mul]
        rfl
      have e2 : (actHom L N γ⁻¹).comp (actL x) = actL (emb L N γ⁻¹ * x) := by
        refine ContinuousLinearMap.ext fun v => ?_
        rw [actL_mul]
        rfl
      rw [e1, e2]
      calc _ ≤ Cφ * Ht (emb L N γ⁻¹ * x) := hCφ _
        _ = Cφ * Ht x := by rw [hHt]
        _ ≤ max Cφ 0 * Ht x := mul_le_mul_of_nonneg_right (le_max_left _ _) (hHt0 x)
    have hb := hC0 _ hx (actL x) _ hM hder
    calc ‖fr (s • eta (actHom L N) P.φ c (k + 1) fun _ => 1) x‖
        = ‖((eta (actHom L N) P.φ c (k + 1) fun _ => 1) (actL x (one L N).1)).compContinuousLinearMap
            (actL x)‖ := by
          unfold fr
          rw [Pi.smul_apply, smul_comp, norm_smul, hs1, one_mul]
      _ ≤ C0 * (max Cφ 0 * Ht x) ^ (k + 1) := hb
      _ = C0 * max Cφ 0 ^ (k + 1) * Ht x ^ (k + 1) := by ring
end PositivityTheory.KB
