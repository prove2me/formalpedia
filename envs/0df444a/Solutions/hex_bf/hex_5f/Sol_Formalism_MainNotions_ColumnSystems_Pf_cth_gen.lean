-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.cth_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:01:42.630621+00:00
-- url     : https://prove2.me/submissions/c4015b00-c592-4e42-b976-9d14a9530ee5

import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
import Definitions.hex_e3.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_OtherEFree
import Theorems.hex_cb.hex_de.Thm_Formalism_MainNotions_ColumnSystems_Pf_yjtZ_mono
import Theorems.hex_47.hex_71.Thm_Formalism_MainNotions_ColumnSystems_Pf_le_add_nat
import Theorems.hex_e3.hex_e6.Thm_Formalism_MainNotions_ColumnSystems_Pf_otherE_free
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c7.hex_63.Thm_Formalism_MainNotions_ColumnSystems_Pf_Ehat_eq
import Theorems.hex_73.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMult_neg
import Theorems.hex_cd.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMult_sum
import Theorems.hex_72.hex_77.Thm_Formalism_MainNotions_ColumnSystems_Pf_chainEmb_inj
import Theorems.hex_71.hex_62.Thm_Formalism_MainNotions_ColumnSystems_Pf_cthL_apply
import Theorems.hex_96.hex_e8.Thm_Formalism_MainNotions_ColumnSystems_Pf_cth_X_pow
import Theorems.hex_ee.hex_48.Thm_Formalism_MainNotions_ColumnSystems_Pf_cth_free
import Theorems.hex_6f.hex_a8.Thm_Formalism_MainNotions_ColumnSystems_Pf_cth_mul_free
import Theorems.hex_7d.hex_24.Thm_Formalism_MainNotions_ColumnSystems_Pf_cth_zero
import Theorems.hex_48.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_freeV_of_vars
import Theorems.hex_50.hex_2d.Thm_Formalism_MainNotions_ColumnSystems_Pf_gen_mem
import Theorems.hex_56.hex_89.Thm_Formalism_MainNotions_ColumnSystems_Pf_isMult_XX
import Theorems.hex_3a.hex_19.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_Ehat
import Theorems.hex_7a.hex_39.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_Eplus
import Theorems.hex_cc.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_X
import Theorems.hex_d5.hex_24.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_add
import Theorems.hex_10.hex_61.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_mul
import Theorems.hex_b7.hex_1a.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_pow
import Theorems.hex_51.hex_ad.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_prod
import Theorems.hex_cd.hex_d6.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_rename
import Theorems.hex_04.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_sum
import Theorems.hex_7f.hex_bf.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_xi
import Theorems.hex_c1.hex_14.Thm_Formalism_MainNotions_ColumnSystems_Pf_tail_chain
import Theorems.hex_60.hex_eb.Thm_Formalism_MainNotions_ColumnSystems_Pf_tieW_ne_tieE
import Theorems.hex_50.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_tie_mem
import Theorems.hex_42.hex_f9.Thm_Formalism_MainNotions_ColumnSystems_Pf_yjtZ_cth
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_85.hex_77.Thm_Formalism_MainNotions_G_Joints_HomD_neg
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_1a.hex_f7.Thm_Formalism_MainNotions_G_Joints_nv_mul
import Theorems.hex_04.hex_45.Thm_Formalism_MainNotions_G_Joints_nv_pow
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_a9.hex_b4.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_Ehat_eq__331ee98288a6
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
attribute [local simp] Formalism.MainNotions.ColumnSystems.Pf.cthL_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero (KK O)] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (D7 : Formalism.BasicNotions.D7) {D : BlockData N} (hT : TieOK D) {thr thr' : Fin D.T.q → WithTop ℤ} (n : ℕ)
    (hthr : ∀ k, thr k + ((n : ℤ) : WithTop ℤ) ≤ thr' k) (v : BVar N r D.T.t) (hv : OddV D v)
    {j : Fin D.T.t → ℕ} {jp : ℕ} (hL : D.LevelOK j jp)
    {y : MvPolynomial (Fin N × Fin r) (KK O)} (hy : y ∈ YjtZ O (r := r) (D.lettersAt j jp) D.T.J thr)
    {g : MvPolynomial (BVar N r D.T.t) (KK O)} (hg : g ∈ XiPolZ O N r D.T.t (D.B - jp)) :
    cth v n ((∏ i, D.Ehat O (r := r) i ^ j i) * tailP O r D jp y g) ∈ SSt O r D thr' := by
  classical
  have hXX : ∀ i c, IsMult O r D.LL.vec D.T.J (tieW hT i) (tieE hT i) (X (tieW hT i, c) * X (tieE hT i, c)) :=
    fun i c => isMult_XX D7 D.LL.vec D.T.J _ _ (tieW_ne_tieE hT i i) (hT.vecE i _) c c
  have hPP : ∀ i, IsMult O r D.LL.vec D.T.J (tieW hT i) (tieE hT i) (-(pairP O r hT i)) :=
    fun i => (IsMult.sum _ fun c _ => hXX i c).neg
  rcases v with ⟨a, c⟩ | ⟨l, s⟩
  ·
    obtain ⟨ha1, ha2⟩ := hv
    obtain ⟨a0, rfl⟩ : ∃ a0 : Fin N, a = Fin.castSucc a0 := ⟨a.castPred ha2, (Fin.castSucc_castPred a ha2).symm⟩
    have ha0 : a0 ≠ D.uPos := fun h => ha1 (by rw [h])
    have hv' : (Sum.inl (Fin.castSucc a0, c) : BVar N r D.T.t) = chainEmb N r D.T.t (a0, c) := rfl
    rw [hv']
    have Hc : ∀ b, b ≤ n → ∃ (cb : ℕ) (yb : MvPolynomial (Fin N × Fin r) (KK O)),
        yb ∈ YjtZ O (r := r) (D.lettersAt j jp) D.T.J (fun k => thr k + ((b : ℤ) : WithTop ℤ)) ∧
        cth (chainEmb N r D.T.t (a0, c)) b (tailP O r D jp y g) = cb • tailP O r D jp yb g := fun b _ =>
      ⟨1, cth (a0, c) b y, yjtZ_cth D7 _ _ b (fun _ => le_rfl) _ hy, by rw [tail_chain D jp a0 ha0 c b y hg, one_smul]⟩
    have hZS : ∀ i', chainEmb N r D.T.t (a0, c) ≠ scalZ N r D.T.t (Fin.castSucc i') ∧
        chainEmb N r D.T.t (a0, c) ≠ scalS N r D.T.t (Fin.castSucc i') := fun i' => by
      constructor <;> simp [chainEmb, scalZ, scalS]
    have hemb : ∀ {x x' : Fin N × Fin r}, x ≠ x' → chainEmb N r D.T.t x ≠ chainEmb N r D.T.t x' :=
      fun h h' => h (chainEmb_inj N r D.T.t h')
    by_cases hW : ∃ i, a0 = tieW hT i
    · obtain ⟨i, rfl⟩ := hW
      refine tie_mem hT n hthr hL i _ (m' := X (chainEmb N r D.T.t (tieE hT i, c)))
        (E' := X (scalZ N r D.T.t (Fin.castSucc i)) * X (scalS N r D.T.t (Fin.castSucc i)) +
          ∑ c' ∈ Finset.univ.erase c, X (chainEmb N r D.T.t (tieW hT i, c')) * X (chainEmb N r D.T.t (tieE hT i, c')))
        ?_ ?_ ?_ (hXX i c) false ?_ ?_ hg Hc
      · rw [Ehat_eq hT, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
        ring
      · exact freeV_of_vars (nv_X (hemb fun h => tieW_ne_tieE hT i i (congrArg Prod.fst h)))
      · refine freeV_of_vars (nv_add (nv_mul (nv_X (hZS i).1) (nv_X (hZS i).2)) (nv_sum _ fun c' hc' =>
          nv_mul (nv_X (hemb fun h => Finset.ne_of_mem_erase hc' (congrArg Prod.snd h).symm))
            (nv_X (hemb fun h => tieW_ne_tieE hT i i (congrArg Prod.fst h)))))
      · simp only [Bool.false_eq_true, if_false, zero_add, map_mul, rename_X]
      · refine otherE_free hT j i fun i' hi' => nv_Ehat hT i' (hZS i').1 (hZS i').2
          (fun c' => hemb fun h => hi' (hT.inj _ _ (congrArg Fin.val (congrArg Prod.fst h)).symm))
          (fun c' => hemb fun h => tieW_ne_tieE hT i i' (congrArg Prod.fst h))
    · by_cases hE : ∃ i, a0 = tieE hT i
      · obtain ⟨i, rfl⟩ := hE
        refine tie_mem hT n hthr hL i _ (m' := X (chainEmb N r D.T.t (tieW hT i, c)))
          (E' := X (scalZ N r D.T.t (Fin.castSucc i)) * X (scalS N r D.T.t (Fin.castSucc i)) +
            ∑ c' ∈ Finset.univ.erase c, X (chainEmb N r D.T.t (tieW hT i, c')) * X (chainEmb N r D.T.t (tieE hT i, c')))
          ?_ ?_ ?_ (hXX i c) false ?_ ?_ hg Hc
        · rw [Ehat_eq hT, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
          ring
        · exact freeV_of_vars (nv_X (hemb fun h => tieW_ne_tieE hT i i (congrArg Prod.fst h).symm))
        · refine freeV_of_vars (nv_add (nv_mul (nv_X (hZS i).1) (nv_X (hZS i).2)) (nv_sum _ fun c' hc' =>
            nv_mul (nv_X (hemb fun h => tieW_ne_tieE hT i i (congrArg Prod.fst h).symm))
              (nv_X (hemb fun h => Finset.ne_of_mem_erase hc' (congrArg Prod.snd h).symm))))
        · simp only [Bool.false_eq_true, if_false, zero_add, map_mul, rename_X]
          ring
        · refine otherE_free hT j i fun i' hi' => nv_Ehat hT i' (hZS i').1 (hZS i').2
            (fun c' => hemb fun h => tieW_ne_tieE hT i' i (congrArg Prod.fst h).symm)
            (fun c' => hemb fun h => hi' (hT.inj _ _ (by
              have := congrArg Fin.val (congrArg Prod.fst h)
              simp only [tieE] at this
              omega)))
      ·
        push_neg at hW hE
        have hfree : FreeV (chainEmb N r D.T.t (a0, c)) (∏ i, D.Ehat O (r := r) i ^ j i) :=
          freeV_of_vars (nv_prod _ fun i' _ => nv_pow (nv_Ehat hT i' (hZS i').1 (hZS i').2
            (fun c' => hemb fun h => hW i' (congrArg Prod.fst h))
            (fun c' => hemb fun h => hE i' (congrArg Prod.fst h))) _)
        rw [cth_mul_free _ _ hfree, tail_chain D jp a0 ha0 c n y hg]
        exact gen_mem D thr' hL (yjtZ_cth D7 _ _ n hthr _ hy) hg
  ·
    have hl : l ≠ Fin.last D.T.t := hv
    obtain ⟨i, rfl⟩ : ∃ i : Fin D.T.t, l = Fin.castSucc i := ⟨l.castPred hl, (Fin.castSucc_castPred l hl).symm⟩
    have hch : ∀ x, chainEmb N r D.T.t x ≠ (Sum.inr (Fin.castSucc i, s) : BVar N r D.T.t) := fun x => by
      simp [chainEmb]
    have hoth : FreeV (Sum.inr (Fin.castSucc i, s) : BVar N r D.T.t) (otherE O r D j i) := by
      refine otherE_free hT j i fun i' hi' => nv_Ehat hT i' ?_ ?_ (fun c' => (hch _).symm) (fun c' => (hch _).symm)
      · simp only [scalZ, ne_eq, Sum.inr.injEq, Prod.mk.injEq, Fin.castSucc_inj, not_and]
        exact fun h => absurd h.symm hi'
      · simp only [scalS, ne_eq, Sum.inr.injEq, Prod.mk.injEq, Fin.castSucc_inj, not_and]
        exact fun h => absurd h.symm hi'
    have hrest : ∀ (F : MvPolynomial (BVar N r D.T.t) (KK O)),
        (Sum.inr (Fin.castSucc i, s) : BVar N r D.T.t) ∉ F.vars →
        (Sum.inr (Fin.castSucc i, s) : BVar N r D.T.t) ∉ (D.Eplus O (r := r) ^ jp * F *
          X (scalZ N r D.T.t (Fin.last D.T.t)) ^ D.zPlus * rename (chainEmb N r D.T.t) y * g).vars := by
      intro F hF
      refine nv_mul (nv_mul (nv_mul (nv_mul (nv_pow (nv_Eplus D ?_ ?_ ?_ ?_) _) hF) (nv_pow (nv_X ?_) _))
        (nv_rename _ hch y)) (nv_xi ?_ hg)
      · simp only [scalZ, ne_eq, Sum.inr.injEq, Prod.mk.injEq, not_and]
        exact fun h => absurd h (Fin.castSucc_lt_last i).ne
      · simp only [scalS, ne_eq, Sum.inr.injEq, Prod.mk.injEq, not_and]
        exact fun h => absurd h (Fin.castSucc_lt_last i).ne
      · intro c'; simp
      · intro c'; simp [xiVar]
      · simp only [scalZ, ne_eq, Sum.inr.injEq, Prod.mk.injEq, not_and]
        exact fun h => absurd h (Fin.castSucc_lt_last i).ne
      · intro c'; simp [xiVar]
    have hpair : (Sum.inr (Fin.castSucc i, s) : BVar N r D.T.t) ∉
        (rename (chainEmb N r D.T.t) (pairP O r hT i)).vars := nv_rename _ hch _
    cases s with
    | false =>
      refine tie_mem hT n hthr hL i _ (m' := X (scalS N r D.T.t (Fin.castSucc i)))
        (E' := rename (chainEmb N r D.T.t) (pairP O r hT i)) (Ehat_eq' hT i) ?_ (freeV_of_vars hpair) (hPP i) true ?_
        hoth hg ?_
      · exact freeV_of_vars (nv_X (by simp [scalS, scalZ]))
      · simp only [if_true]
        rw [Ehat_eq' hT i, map_neg]
        ring
      · intro b _
        refine ⟨(D.T.z i).choose b, y, yjtZ_mono _ _ (fun k => le_add_nat _ b) hy, ?_⟩
        have e : tailP O r D jp y g = (D.Eplus O (r := r) ^ jp *
            (∏ i' ∈ Finset.univ.erase i, X (scalZ N r D.T.t (Fin.castSucc i')) ^ D.T.z i') *
            X (scalZ N r D.T.t (Fin.last D.T.t)) ^ D.zPlus * rename (chainEmb N r D.T.t) y * g) *
            X (scalZ N r D.T.t (Fin.castSucc i)) ^ D.T.z i := by
          unfold tailP
          rw [← Finset.mul_prod_erase Finset.univ (fun i' => (X (scalZ N r D.T.t (Fin.castSucc i')) :
            MvPolynomial (BVar N r D.T.t) (KK O)) ^ D.T.z i') (Finset.mem_univ i)]
          ring
        have hfr := freeV_of_vars (hrest (∏ i' ∈ Finset.univ.erase i, X (scalZ N r D.T.t (Fin.castSucc i')) ^ D.T.z i')
          (nv_prod _ fun i' hi' => nv_pow (nv_X (by
            simp only [scalZ, ne_eq, Sum.inr.injEq, Prod.mk.injEq, Fin.castSucc_inj, and_true]
            exact fun h => Finset.ne_of_mem_erase hi' h.symm)) _))
        have hfr' : FreeV (scalZ N r D.T.t (Fin.castSucc i)) _ := hfr
        rw [e, cth_mul_free _ _ hfr', cth_X_pow, mul_smul_comm]
    | true =>
      refine tie_mem hT n hthr hL i _ (m' := X (scalZ N r D.T.t (Fin.castSucc i)))
        (E' := rename (chainEmb N r D.T.t) (pairP O r hT i)) ?_ ?_ (freeV_of_vars hpair) (hPP i) true ?_
        hoth hg ?_
      · rw [Ehat_eq' hT i]
        unfold scalS
        ring
      · exact freeV_of_vars (nv_X (by simp [scalZ]))
      · simp only [if_true]
        rw [Ehat_eq' hT i, map_neg]
        unfold scalS
        ring
      · intro b _
        have hfr : FreeV (Sum.inr (Fin.castSucc i, true) : BVar N r D.T.t) (tailP O r D jp y g) := by
          unfold tailP
          exact freeV_of_vars (hrest _ (nv_prod _ fun i' _ => nv_pow (nv_X (by simp [scalZ])) _))
        by_cases hb : b = 0
        · subst hb
          exact ⟨1, y, yjtZ_mono _ _ (fun k => le_add_nat _ 0) hy, by rw [cth_zero, one_smul]⟩
        · exact ⟨0, y, yjtZ_mono _ _ (fun k => le_add_nat _ b) hy, by rw [cth_free _ hfr hb, zero_smul]⟩
end Formalism.MainNotions.ColumnSystems.Pf
