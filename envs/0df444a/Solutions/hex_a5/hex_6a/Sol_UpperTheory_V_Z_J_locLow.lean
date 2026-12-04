-- Prove2me | solution 1 for UpperTheory.V.Z.J.locLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:21:03.462697+00:00
-- url     : https://prove2.me/submissions/33dd05b1-095e-495d-83bf-e0ae6cecd1b6

import Definitions.hex_83.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnitStep
import Definitions.hex_4b.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_CjFacts
import Definitions.hex_81.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_DualCard
import Definitions.hex_7a.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_WtCut
import Definitions.hex_af.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_OkFin
import Definitions.hex_1e.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_LocLow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_8a.hex_db.Thm_UpperTheory_V_Z_J_cjFacts
import Theorems.hex_f7.hex_9e.Thm_UpperTheory_V_Z_J_okFin
import Theorems.hex_1f.hex_2f.Thm_UpperTheory_V_Z_J_wtCut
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J
namespace UpperTheory.V.Z.J
private theorem triG_card (A : Type) [CommRing A] [Finite A] : Nat.card A ^ 6 ≤ Nat.card (triG A) := by
  classical
  let f : ({p : Fin 3 × Fin 3 // p.1 ≤ p.2} → A) → triG A := fun g =>
    ⟨fun i j => if h : i ≤ j then g ⟨(i, j), h⟩ else 0, by
      show UpT _
      intro i j hij
      simp [not_le.mpr hij]⟩
  have hf : Function.Injective f := by
    intro g g' hgg
    funext p
    have := congrArg (fun x : triG A => (x : Matrix (Fin 3) (Fin 3) A) p.1.1 p.1.2) hgg
    simpa [f, p.2] using this
  have h1 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fun] at h1
  have h6 : Nat.card {p : Fin 3 × Fin 3 // p.1 ≤ p.2} = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  rwa [h6] at h1
private theorem local_lower_triangular_cohomology (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [Finite A] (D : Type) [Group D]
    [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) (ε : D →* ℤ_[l]ˣ) (d k : ℕ) (hk : 0 < k)
    (hA : ∀ x : A, l ^ k • x = 0) (hLE : LE l D ε d) (hI : GenI l I d)
    (c : D → Matrix (Fin 3) (Fin 3) A → Matrix (Fin 3) (Fin 3) A)
    (ρ : Representation ℤ D (Matrix (Fin 3) (Fin 3) A)) (hc : ∀ s X, ρ s X = c s X) (ho : IsOpen (ρ.ker : Set D))
    (hT : ∀ s X, UpT X → UpT (c s X) ∧ ∀ i, c s X i i = X i i)
    (W : Set (D → Matrix (Fin 3) (Fin 3) A))
    (hW : ∀ z, z ∈ W ↔ IsLocallyConstant z ∧ (∀ s s', z (s * s') = z s + c s (z s')) ∧ (∀ s, UpT (z s)) ∧
      ∀ s ∈ I, ∀ i, z s i i = 0) :
    W.Finite ∧ Nat.card A ^ (6 + 3 * d) ≤ W.ncard := by
  classical
  have hAm : ∀ x : Matrix (Fin 3) (Fin 3) A, l ^ k • x = 0 := fun x => by
    ext i j; simp [hA]
  have hWZ : W ⊆ Zc ρ := fun z hz => by
    obtain ⟨h1, h2, -, -⟩ := (hW z).1 hz
    exact ⟨h1, fun s t => by rw [h2, hc]⟩
  have hWfin : W.Finite := ((hLE k hk _ ρ hAm ho).1).subset hWZ
  refine ⟨hWfin, ?_⟩
  have hmem : ∀ s (x : triG A), ρ s x.1 ∈ triG A := fun s x => by
    show UpT _
    rw [hc]; exact (hT s x.1 x.2).1
  let f : D → (triG A →+ triG A) := fun s =>
    { toFun := fun x => ⟨ρ s x.1, hmem s x⟩
      map_zero' := Subtype.ext (map_zero (ρ s))
      map_add' := fun x y => Subtype.ext (map_add (ρ s) x.1 y.1) }
  let ρ' : Representation ℤ D (triG A) :=
    { toFun := fun s => (f s).toIntLinearMap
      map_one' := LinearMap.ext fun x => Subtype.ext (by
        show ρ 1 x.1 = x.1
        rw [map_one]; rfl)
      map_mul' := fun s t => LinearMap.ext fun x => Subtype.ext (by
        show ρ (s * t) x.1 = ρ s (ρ t x.1)
        rw [map_mul]; rfl) }
  have hρ' : ∀ s (x : triG A), (ρ' s x).1 = ρ s x.1 := fun s x => rfl
  have hker' : IsOpen (ρ'.ker : Set D) := by
    refine Subgroup.isOpen_mono (fun s hs => ?_) ho
    rw [MonoidHom.mem_ker] at hs ⊢
    exact LinearMap.ext fun x => Subtype.ext (by rw [hρ', hs]; rfl)
  have hNk : ∀ x : triG A, l ^ k • x = 0 := fun x =>
    Subtype.ext (by rw [AddSubgroup.coe_nsmul, hAm]; rfl)
  obtain ⟨hZfin, hZcard⟩ := hLE k hk (triG A) ρ' hNk hker'
  have h0 : (0 : D → triG A) ∈ Zc ρ' := ⟨IsLocallyConstant.const 0, fun s t => by simp⟩
  have hpos : 0 < (Zc ρ').ncard := (Set.ncard_pos hZfin).mpr ⟨0, h0⟩
  have hHom : 0 < (HomMu l k ε ρ').ncard := by
    rcases Nat.eq_zero_or_pos (HomMu l k ε ρ').ncard with h | h
    · rw [hZcard, h, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact h
  have hbig : Nat.card A ^ (6 + 6 * d) ≤ (Zc ρ').ncard := by
    rw [hZcard]
    calc Nat.card A ^ (6 + 6 * d) = (Nat.card A ^ 6) ^ (1 + d) := by
          rw [← pow_mul]; congr 1; ring
      _ ≤ Nat.card (triG A) ^ (1 + d) := Nat.pow_le_pow_left (triG_card A) _
      _ ≤ _ := Nat.le_mul_of_pos_right _ hHom
  let Z := zcG ρ'
  haveI : Finite Z := hZfin.to_subtype
  let p : Fin 3 → (triG A →+ A) := fun j =>
    { toFun := fun x => x.1 j j, map_zero' := rfl, map_add' := fun x y => rfl }
  have hp : ∀ z ∈ Z, IsLocallyConstant z ∧
      ∀ (j : Fin 3) (s s' : D), p j (z (s * s')) = p j (z s) + p j (z s') := by
    intro z hz
    have hz' : z ∈ Zc ρ' := hz
    refine ⟨hz'.1, fun j s s' => ?_⟩
    show (z (s * s')).1 j j = (z s).1 j j + (z s').1 j j
    rw [hz'.2 s s']
    show (z s).1 j j + (ρ s (z s').1) j j = _
    rw [hc, (hT s _ (z s').2).2 j]
  have hcut := wtCut l D I d k 3 A (triG A) hI hA Z inferInstance p hp
  have hZc : Nat.card Z = (Zc ρ').ncard := Nat.card_coe_set_eq (Zc ρ')
  have hSW : {z | z ∈ Z ∧ ∀ (j : Fin 3), ∀ s ∈ I, p j (z s) = 0}.ncard ≤ W.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun z s => (z s).1) ?_ ?_ hWfin
    · rintro z ⟨hz, hI0⟩
      have hz' : z ∈ Zc ρ' := hz
      rw [hW]
      refine ⟨hz'.1.comp _, fun s s' => ?_, fun s => (z s).2, fun s hs i => hI0 i s hs⟩
      show (z (s * s')).1 = (z s).1 + c s (z s').1
      rw [hz'.2 s s', ← hc]; rfl
    · intro z _ z' _ h
      funext s; exact Subtype.ext (congrFun h s)
  have hApos : 0 < Nat.card A ^ (3 * d) := pow_pos Nat.card_pos _
  refine Nat.le_of_mul_le_mul_right ?_ hApos
  calc Nat.card A ^ (6 + 3 * d) * Nat.card A ^ (3 * d) = Nat.card A ^ (6 + 6 * d) := by
        rw [← pow_add]; congr 1; ring
    _ ≤ (Zc ρ').ncard := hbig
    _ = Nat.card Z := hZc.symm
    _ ≤ _ := hcut
    _ ≤ W.ncard * Nat.card A ^ (3 * d) := Nat.mul_le_mul_right _ hSW
end UpperTheory.V.Z.J
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J
namespace UpperTheory.V.Z.J
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (I : Subgroup D) (ε : D →* ℤ_[l]ˣ) (d : ℕ) (t : D →* GL (Fin 3) O), (l : O) ≠ 0 → LE l D ε d → GenI l I d → TriRep t → ∀ k, 0 < k → (ZF (l := l) I k t).Finite ∧ Nat.card (Ok l O k) ^ (6 + 3 * d) ≤ (ZF (l := l) I k t).ncard := by
  intro l _ O _ _ _ _ _ D _ _ _ _ I ε d t hl hLE hI ht k hk
  obtain ⟨hf, -, hA, -⟩ := okFin l O hl
  obtain ⟨⟨ρ, hc, ho⟩, -, hT, -⟩ := cjFacts l O D t k hl ht
  haveI := hf k
  exact local_lower_triangular_cohomology l (Ok l O k) D I ε d k hk (hA k) hLE hI (cj k t) ρ hc ho
    (fun s X hX => ⟨(hT s X hX).1, (hT s X hX).2.1⟩) _ (fun _ => Iff.rfl)
end UpperTheory.V.Z.J
