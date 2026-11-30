-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.InvW.invLevCore_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:24:57.539451+00:00
-- url     : https://prove2.me/submissions/41af2381-91b7-4c9d-844a-29c55dc35b4f

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_db.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrecompConst
import Definitions.hex_b4.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalInputsFromLiterature
import Definitions.hex_07.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvLevCoreOf
import Theorems.hex_e7.hex_64.Thm_Formalism_CL_CSharpG_gen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3a.hex_96.Thm_Formalism_MainNotions_N_Ln03_precomp_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot80_KL_ps_mem
import Theorems.hex_56.hex_cf.Thm_Formalism_MainNotions_UnusedSlot80_RatW_letE_idem
import Theorems.hex_96.hex_b2.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_ps_mem
import Theorems.hex_85.hex_a2.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_prod_mem
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_91.hex_a9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_letE_mem_A__2af2124665f3
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.InvW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
attribute [instance] LevEv.fF LevEv.algOF
namespace Formalism.MainNotions.UnusedSlot80.InvW
theorem _root_.solution (W : LocWach PD LL O v n) (hπ : W.π₀ ∈ W.AΔ) (hL : ∀ a s, LevEv W a s)
    (hPC : InvCut.PrecompConst) : CutU.InvLevCore W := by
  intro _hA _hp a s T e hsT f hf hγ
  obtain ⟨u, hu, hfu⟩ := hf
  obtain ⟨κ, v, hv, hfv⟩ := hγ
  let L := hL a s
  letI : Field L.F := L.fF
  letI : Algebra O L.F := L.algOF
  set D : LetA O n := ∏ t ∈ T, ps W t ^ e t with hDdef
  set U : LetA O n := letE a * 1 * u with hUdef
  have hDΔ : D ∈ W.AΔ := Subalgebra.prod_mem _ fun t _ => Subalgebra.pow_mem _ (RatW.ps_mem W hπ t) _
  have hUΔ : U ∈ W.AΔ := W.AΔ.mul_mem (W.AΔ.mul_mem (Formalism.MainNotions.UnusedSlot80.SatPW.letE_mem_AΔ W a) (W.AΔ.one_mem)) hu
  have hUe : letE a * U = U := by rw [hUdef, ← mul_assoc, ← mul_assoc, RatW.letE_idem]

  have hp0 : ((PD.p : ℕ) : L.F) ≠ 0 := L.hp
  have hγE' : algebraMap (LetA O n) W.EE (W.γA W.gam D) * W.γE W.gam f =
      algebraMap (LetA O n) W.EE (W.γA W.gam U) := by
    have h1 : W.γE W.gam (algebraMap (LetA O n) W.EE D * f) = W.γE W.gam (algebraMap (LetA O n) W.EE U) := by
      rw [hfu]
    rw [map_mul, W.γE_ext, W.γE_ext] at h1
    exact h1
  have hA : ((PD.p : ℕ) : LetA O n) ^ κ * (D * W.γA W.gam U - W.γA W.gam D * U) =
      W.γA W.gam D * (letE a * ps W s * v) := by
    apply W.EE_inj
    simp only [lE] at hfv
    simp only [map_mul, map_sub, map_pow, map_natCast] at hfv ⊢
    linear_combination (-(((PD.p : ℕ) : W.EE) ^ κ * algebraMap (LetA O n) W.EE D)) * hγE' +
      (((PD.p : ℕ) : W.EE) ^ κ * algebraMap (LetA O n) W.EE (W.γA W.gam D)) * hfu +
      algebraMap (LetA O n) W.EE (W.γA W.gam D) * hfv
  have hevD : ∀ ζ, L.ev ζ D ≠ 0 := fun ζ => by
    rw [hDdef, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun t ht => by
      rw [map_pow]; exact pow_ne_zero _ (L.ev_pt t (fun h => hsT (h ▸ ht)) ζ)
  have hevA : ∀ ζ, L.ev ζ D * L.ev ζ (W.γA W.gam U) = L.ev ζ (W.γA W.gam D) * L.ev ζ U := fun ζ => by
    have h1 := congrArg (L.ev ζ) hA
    simp only [map_mul, map_sub, map_pow, map_natCast, L.ev_ps, mul_zero, zero_mul] at h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hp0))
  let h : Rs L.F PD.p s → L.F := fun ζ => L.ev ζ U / L.ev ζ D
  have hinvΔ : ∀ δ ∈ W.DelF, ∀ ζ, h (powR L.F PD.p s (L.σ δ) ζ) = h ζ := fun δ hδ ζ => by
    simp only [h]
    rw [← L.ev_γ, ← L.ev_γ, hUΔ δ hδ, hDΔ δ hδ]
  have hinvγ : ∀ ζ, h (powR L.F PD.p s (L.σ W.gam) ζ) = h ζ := fun ζ => by
    simp only [h]
    rw [← L.ev_γ, ← L.ev_γ]
    have hγD : L.ev ζ (W.γA W.gam D) ≠ 0 := by rw [L.ev_γ]; exact hevD _
    rw [div_eq_div_iff hγD (hevD ζ)]
    linear_combination hevA ζ
  obtain ⟨c, hc⟩ := hPC L.F PD.p s _ L.gen h (by
    rintro x (rfl | ⟨δ, hδ, rfl⟩)
    · funext ζ; rw [precomp_apply]; exact hinvγ ζ
    · funext ζ; rw [precomp_apply]; exact hinvΔ δ hδ ζ)
  have hUc : ∀ ζ, L.ev ζ U = c * L.ev ζ D := fun ζ => by
    have := hc ζ
    simp only [h] at this
    rw [div_eq_iff (hevD ζ)] at this
    exact this
  obtain ⟨κ1, x, hx⟩ := L.rat U hUΔ D hDΔ hevD c hUc
  set g : LetA O n := ((PD.p : ℕ) : LetA O n) ^ κ1 * U - algebraMap O (LetA O n) x * D with hgdef
  have hgΔ : g ∈ W.AΔ := W.AΔ.sub_mem (W.AΔ.mul_mem (W.AΔ.pow_mem (W.AΔ.natCast_mem _) _) hUΔ)
    (W.AΔ.mul_mem (W.AΔ.algebraMap_mem x) hDΔ)
  have hg0 : ∀ ζ, L.ev ζ g = 0 := fun ζ => by
    rw [hgdef, map_sub, map_mul (L.ev ζ) (((PD.p : ℕ) : LetA O n) ^ κ1) U,
      map_mul (L.ev ζ) (algebraMap O (LetA O n) x) D, map_pow, map_natCast, L.ev_O, hUc ζ, ← hx]
    ring
  obtain ⟨κ2, w, hw, hgw⟩ := L.div g hgΔ hg0
  refine ⟨κ1 + κ2, ((PD.p : ℕ) : O) ^ κ2 * x, w, hw, ?_⟩
  have hlw : letE a * ps W s * w = ps W s * w := by
    calc letE a * ps W s * w = letE a * (ps W s * w) := mul_assoc _ _ _
      _ = letE a * (((PD.p : ℕ) : LetA O n) ^ κ2 * (letE a * g)) := by rw [hgw]
      _ = ((PD.p : ℕ) : LetA O n) ^ κ2 * ((letE a * letE a) * g) := by ring
      _ = ps W s * w := by rw [RatW.letE_idem, hgw]
  rw [hlw, ← hgw]
  have hO : algebraMap O W.EE (((PD.p : ℕ) : O) ^ κ2 * x) =
      algebraMap (LetA O n) W.EE (algebraMap O (LetA O n) (((PD.p : ℕ) : O) ^ κ2 * x)) :=
    IsScalarTower.algebraMap_apply O (LetA O n) W.EE _
  rw [hO]
  simp only [lE, hgdef]
  have hUe' : letE a * (((PD.p : ℕ) : LetA O n) ^ κ1 * U - algebraMap O (LetA O n) x * D) =
      ((PD.p : ℕ) : LetA O n) ^ κ1 * U - letE a * algebraMap O (LetA O n) x * D := by
    rw [mul_sub, mul_left_comm, hUe, mul_assoc]
  rw [hUe']
  simp only [map_mul, map_sub, map_pow, map_natCast] at hfu ⊢
  linear_combination (((PD.p : ℕ) : W.EE) ^ (κ1 + κ2)) * hfu
end Formalism.MainNotions.UnusedSlot80.InvW
