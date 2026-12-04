-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.level_expansion_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:49.892561+00:00
-- url     : https://prove2.me/submissions/f3673a6c-cd14-4792-ae72-db4ebb649fe4

import Definitions.hex_ff.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PrimitiveRootPowPrime
import Definitions.hex_cd.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CrystallineToDeRhamInjective
import Definitions.hex_6b.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfKapUnit
import Definitions.hex_51.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvLoc
import Definitions.hex_03.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvExp
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_64.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_FrobeniusCoeffSupportBddBelow
import Theorems.hex_6c.hex_73.Thm_Formalism_MainNotions_N_Ln03_Pf_expansion_Phi_one
import Theorems.hex_f5.hex_34.Thm_Formalism_MainNotions_N_Ln03_Pf_isUnit_iterate_of_isUnit
import Theorems.hex_f0.hex_b4.Thm_Formalism_MainNotions_N_Ln03_Pf_product_frobenius_Q_pow
import Theorems.hex_da.hex_cf.Thm_Formalism_MainNotions_N_Ln03_Pf_frobenius_iterate_eq_prod
import Theorems.hex_8a.hex_fc.Thm_Formalism_MainNotions_N_Ln03_Pf_coord_t_frobenius_iterate
import Theorems.hex_e8.hex_b4.Thm_Formalism_ExponentWindows_E_Prim_GU_mul
import Theorems.hex_34.hex_ec.Thm_Formalism_ExponentWindows_E_Prim_GU_pow
import Theorems.hex_8d.hex_03.Thm_Formalism_ExponentWindows_E_Prim_QQ_mul
import Theorems.hex_0d.hex_a1.Thm_Formalism_ExponentWindows_E_Prim_QQ_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1f.hex_73.Thm_Formalism_MainNotions_N_Ln03_Pf_ConvolutionAlt_cv_eq_sum
import Theorems.hex_56.hex_b7.Thm_Formalism_MainNotions_N_Ln03_Pf_ConvolutionAlt_cv_low
import Theorems.hex_30.hex_52.Thm_Formalism_MainNotions_N_Ln03_Pf_ConvolutionAlt_cv_mul
import Theorems.hex_40.hex_eb.Thm_Formalism_MainNotions_N_Ln03_Pf_LvLoc_phiIt_mem
import Theorems.hex_9b.hex_68.Thm_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp_coeff_expN
import Theorems.hex_73.hex_83.Thm_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp_coeff_smul
import Theorems.hex_bc.hex_92.Thm_Formalism_MainNotions_N_Ln03_Pf_convolution_one
import Theorems.hex_87.hex_8d.Thm_Formalism_MainNotions_N_Ln03_Pf_levelExpansion_smul
import Theorems.hex_89.hex_5f.Thm_Formalism_MainNotions_N_Ln03_Pf_phiIt_levB
import Theorems.hex_e7.hex_d3.Thm_Formalism_MainNotions_N_Ln03_map_eval_rhoL
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_pow
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_63.hex_fe.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp___coefN_5042905f25a8
import Theorems.hex_87.hex_5e.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_Pf_LvExp___smul_a9a61445bdd0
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
open Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {c : ZMod n} {ell : ℕ}
    (s : ℕ) (hs : s < ell) (m : ℕ) (hP5 : ∀ i, (latOf C).P5M i m)
    (hQ : ∃ u : (LetA O n)ˣ, W.Q = (u : LetA O n) * qP W)
    (levN_eq : ∀ (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL) (x : ↥(W.N T)) (k : ℤ),
      W.levN T i ζ x k = ιV PD (LL := LL) (V := T.V) (Lb.levB T i ζ x k))
    (levB_φ : ∀ (i : ZMod n) (ζ : LL), (∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) → ∀ (x : ↥(W.N T)) (m : ℕ)
      (hx : W.Q ^ m • W.φD T (x : W.DD T) ∈ W.N T) (k : ℤ),
      Lb.levB T i ζ ⟨W.Q ^ m • W.φD T (x : W.DD T), hx⟩ k =
        ∑ᶠ j : ℕ, PowerSeries.coeff j (W.lev i ζ (W.Q ^ m)) •
          (((PD.p : LL) ^ (k - (j : ℤ))) •
            φVB PD (LL := LL) (V := T.V) (Lb.levB T (i - 1) (ζ ^ PD.p) x (k - (j : ℤ)))))
    (lev_φ : ∀ (i : ZMod n) (ζ : LL), (∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) → ∀ f : LetA O n,
      W.lev i ζ (W.φA f) = PowerSeries.rescale (PD.p : LL) (W.lev (i - 1) (ζ ^ PD.p) f))
    (hp0 : (PD.p : LL) ≠ 0)
    (x : C.V) (hx : x ∈ (latOf C).N (c - (ell : ZMod n)))
    (a : PowerSeries O) (z : C.V) (hz : C.t c z ∈ W.N T)
    (hkz : C.t c z = (baseIdOf hR).d (a * ∏ r ∈ Finset.range ell, (baseIdOf hR).Bs.p r ^ m) •
      (W.φD T)^[ell] (C.t (c - (ell : ZMod n)) x)) :
    expN Lb s T c ⟨C.t c z, hz⟩ =
      HahnSeries.ofPowerSeries ℤ (KsW W s) (rhoL hR c s (a * ∏ r ∈ Finset.range ell, (baseIdOf hR).Bs.p r ^ m)) •
        constLaurentSeries Lb s T c ell ⟨C.t (c - (ell : ZMod n)) x, hx⟩ := by
  obtain ⟨u, hu⟩ := hQ
  obtain ⟨Pm, hPm⟩ : ∃ Pm : PowerSeries O, Pm = ∏ s ∈ Finset.range ell, (baseIdOf hR).Bs.p s ^ m := ⟨_, rfl⟩
  rw [← hPm] at hkz ⊢
  obtain ⟨U, hUdef⟩ : ∃ U : LetA O n, U = ∏ r ∈ Finset.range ell, W.φA^[r] ((u : LetA O n) ^ m) := ⟨_, rfl⟩
  have hU : IsUnit U := by
    rw [hUdef]
    exact Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2) isUnit_one
      (fun r _ => isUnit_iterate_of_isUnit W.φA (u.isUnit.pow m) r)

  have hchain : ∀ i, phiIt W T m (C.t (c - (ell : ZMod n)) x) i =
      (∏ r ∈ Finset.range i, W.φA^[r] ((u : LetA O n) ^ m)) •
        C.t (c - (ell : ZMod n) + (i : ZMod n))
          ((∏ r ∈ Finset.range i, (baseIdOf hR).Bs.p r ^ m) • (latOf C).phiIt (c - (ell : ZMod n)) i x) := by
    intro i
    rw [frobenius_iterate_eq_prod, product_frobenius_Q_pow hR m u hu, C.t_smul, coord_t_frobenius_iterate, mul_smul]
  have hN : ∀ i ≤ ell, phiIt W T m (C.t (c - (ell : ZMod n)) x) i ∈ W.N T := by
    intro i _
    rw [hchain i]
    exact (W.N T).smul_mem _ (LvLoc.phiIt_mem (latOf C) m hP5 (c - (ell : ZMod n)) i x hx)
  have hxell : phiIt W T m (C.t (c - (ell : ZMod n)) x) ell =
      U • (baseIdOf hR).d Pm • (W.φD T)^[ell] (C.t (c - (ell : ZMod n)) x) := by
    rw [frobenius_iterate_eq_prod, product_frobenius_Q_pow hR m u hu, mul_smul, hUdef, hPm]
  have hsub : (baseIdOf hR).d a • (⟨phiIt W T m (C.t (c - (ell : ZMod n)) x) ell, hN ell le_rfl⟩ : ↥(W.N T)) =
      U • (⟨C.t c z, hz⟩ : ↥(W.N T)) := by
    apply Subtype.ext
    show (baseIdOf hR).d a • phiIt W T m (C.t (c - (ell : ZMod n)) x) ell = U • C.t c z
    rw [hxell, hkz, map_mul, mul_smul, smul_comm ((baseIdOf hR).d a) U]

  obtain ⟨m₀, hm₀⟩ := Lb.supp T (c - (ell : ZMod n)) 1 ⟨C.t (c - (ell : ZMod n)) x, hx⟩
  have hg : ∀ k' < m₀, (fun k => ((PD.p : LL) ^ ((ell : ℤ) * k)) • (φVB PD (LL := LL) (V := T.V))^[ell]
            (Lb.levB T (c - (ell : ZMod n)) 1 ⟨C.t (c - (ell : ZMod n)) x, hx⟩ k)) k' = 0 := fun k' hk' => by
    show ((PD.p : LL) ^ ((ell : ℤ) * k')) • (φVB PD (LL := LL) (V := T.V))^[ell]
      (Lb.levB T (c - (ell : ZMod n)) 1 ⟨C.t (c - (ell : ZMod n)) x, hx⟩ k') = 0
    rw [hm₀ k' hk', Function.iterate_fixed (map_zero _), smul_zero]

  have hexp : ∀ ζ : Rs LL PD.p s, ∀ k' : ℤ,
      Lb.levB T c (ζ : LL) ⟨C.t c z, hz⟩ k' = cv (W.lev c (ζ : LL) ((baseIdOf hR).d (a * Pm))) (fun k => ((PD.p : LL) ^ ((ell : ℤ) * k)) • (φVB PD (LL := LL) (V := T.V))^[ell]
            (Lb.levB T (c - (ell : ZMod n)) 1 ⟨C.t (c - (ell : ZMod n)) x, hx⟩ k)) k' := by
    intro ζ
    have hζ : IsPrimitiveRoot (ζ : LL) (PD.p ^ (s + 1)) :=
      (mem_primitiveRoots (pow_pos (Fact.out : PD.p.Prime).pos _)).1 ζ.2
    obtain ⟨Uu, hUu⟩ := hU
    obtain ⟨mz, hmz⟩ := Lb.supp T c (ζ : LL) ⟨C.t c z, hz⟩
    have hfx : Lb.levB T c (ζ : LL) ⟨phiIt W T m (C.t (c - (ell : ZMod n)) x) ell, hN ell le_rfl⟩ =
        cv (W.lev c (ζ : LL) (U * (baseIdOf hR).d Pm)) (fun k => ((PD.p : LL) ^ ((ell : ℤ) * k)) • (φVB PD (LL := LL) (V := T.V))^[ell]
            (Lb.levB T (c - (ell : ZMod n)) 1 ⟨C.t (c - (ell : ZMod n)) x, hx⟩ k)) := by
      funext k''
      rw [phiIt_levB Lb T levB_φ lev_φ hp0 m c ell _ hN s hs (ζ : LL) hζ k'', product_frobenius_Q_pow hR m u hu,
        ← hUdef, ← hPm]
    have hmul : W.lev c (ζ : LL) ((baseIdOf hR).d a) * W.lev c (ζ : LL) (U * (baseIdOf hR).d Pm) =
        W.lev c (ζ : LL) U * W.lev c (ζ : LL) ((baseIdOf hR).d (a * Pm)) := by
      simp only [map_mul]
      ring
    have h1 : ∀ k', cv (W.lev c (ζ : LL) U) (Lb.levB T c (ζ : LL) ⟨C.t c z, hz⟩) k' =
        cv (W.lev c (ζ : LL) U) (cv (W.lev c (ζ : LL) ((baseIdOf hR).d (a * Pm))) (fun k => ((PD.p : LL) ^ ((ell : ℤ) * k)) • (φVB PD (LL := LL) (V := T.V))^[ell]
            (Lb.levB T (c - (ell : ZMod n)) 1 ⟨C.t (c - (ell : ZMod n)) x, hx⟩ k))) k' := by
      intro k'
      rw [← levelExpansion_smul levN_eq T c (ζ : LL) U _ k', ← hsub, levelExpansion_smul levN_eq T c (ζ : LL) _ _ k',
        hfx, ← cv_mul _ _ _ m₀ hg k', hmul, cv_mul _ _ _ m₀ hg k']
    have hG' : ∀ k' < m₀, cv (W.lev c (ζ : LL) ((baseIdOf hR).d (a * Pm))) (fun k => ((PD.p : LL) ^ ((ell : ℤ) * k)) • (φVB PD (LL := LL) (V := T.V))^[ell]
            (Lb.levB T (c - (ell : ZMod n)) 1 ⟨C.t (c - (ell : ZMod n)) x, hx⟩ k)) k' = 0 :=
      fun k' hk' => cv_low _ _ m₀ hg k' hk'
    have hinv : W.lev c (ζ : LL) (↑Uu⁻¹ : LetA O n) * W.lev c (ζ : LL) U = 1 := by
      rw [← map_mul, ← hUu, Units.inv_mul, map_one]
    intro k'
    rw [← convolution_one (R := LL) (Lb.levB T c (ζ : LL) ⟨C.t c z, hz⟩) k', ← hinv,
      cv_mul _ _ _ mz hmz k', show cv (W.lev c (ζ : LL) U)
        (Lb.levB T c (ζ : LL) ⟨C.t c z, hz⟩) = _ from funext h1,
      ← cv_mul _ _ _ m₀ hG' k', hinv, convolution_one (R := LL)]

  apply (HahnModule.of (KsW W s)).symm.injective
  ext k'
  obtain ⟨N, hN'⟩ : ∃ N : ℕ, k' - m₀ < N := ⟨(k' - m₀).toNat + 1, by omega⟩
  have hGlow : ∀ k'' < m₀, ((HahnModule.of (KsW W s)).symm
      (constLaurentSeries Lb s T c ell ⟨C.t (c - (ell : ZMod n)) x, hx⟩)).coeff k'' = 0 := fun k'' hk'' => by
    show (1 : KsW W s) ⊗ₜ[LL] frobeniusCoeff Lb T c ell ⟨C.t (c - (ell : ZMod n)) x, hx⟩ k'' = 0
    rw [frobeniusCoeff_low_eq_zero Lb T c ell _ m₀ hm₀ k'' hk'', TensorProduct.tmul_zero]
  rw [Pf_LvExp_coeff_smul _ _ m₀ hGlow k' N hN', Pf_LvExp_coeff_expN]
  apply (Pf_LvExp_Φ W s (Dc W T c)).injective
  funext ζ
  rw [map_sum, Finset.sum_apply]
  simp only [Pf_LvExp_Φ_smul]
  apply Subtype.ext
  rw [Pf_LvExp_Φ_coefN, hexp ζ k', cv_eq_sum _ _ m₀ hg k' N hN', Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (PowerSeries.coeff i (rhoL hR c s (a * Pm))) ζ =
      PowerSeries.coeff i (W.lev c (ζ : LL) ((baseIdOf hR).d (a * Pm))) := by
    have := congrArg (PowerSeries.coeff i) (map_eval_rhoL hR c s (a * Pm) ζ)
    rw [PowerSeries.coeff_map] at this
    exact this
  rw [Submodule.coe_smul, hc]
  congr 1
  show _ = ((Pf_LvExp_Φ W s (Dc W T c) ((1 : KsW W s) ⊗ₜ[LL]
    frobeniusCoeff Lb T c ell ⟨C.t (c - (ell : ZMod n)) x, hx⟩ (k' - i)) ζ : Dc W T c) : T.V ⊗[Qp] B)
  rw [expansion_Phi_one]
  rfl
end Formalism.MainNotions.N.Ln03.Pf
