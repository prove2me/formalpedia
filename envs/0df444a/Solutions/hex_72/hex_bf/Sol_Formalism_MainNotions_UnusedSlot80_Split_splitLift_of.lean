-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Split.splitLift_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:31:17.009129+00:00
-- url     : https://prove2.me/submissions/793f13f2-d094-4814-b80e-c047cb229381

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Theorems.hex_69.hex_f0.Thm_Formalism_MainNotions_UnusedSlot80_Split_arith_h
import Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_UnusedSlot80_Split_jumpsLe_of_win
import Theorems.hex_76.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_Split_lA_pow_smul
import Theorems.hex_a3.hex_37.Thm_Formalism_MainNotions_UnusedSlot80_Split_InFN_sum
import Theorems.hex_64.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_Split_sum_arcs
import Theorems.hex_78.hex_b3.Thm_Formalism_MainNotions_UnusedSlot80_Split_sum_prev
import Theorems.hex_d9.hex_ce.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split_map__pow_7a18b13bed1a
import Theorems.hex_58.hex_86.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split__pow_smulA_4b20ba302b36
import Theorems.hex_a8.hex_b7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split__A_pow_lA_2954776e8f68
import Theorems.hex_04.hex_02.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split__pow_smulO_6159fa7334d4
import Theorems.hex_22.hex_48.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split___letE_e_6b33b42186ff
import Theorems.hex_70.hex_5b.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split____pow_ac0d9041fc1d
import Theorems.hex_d3.hex_4a.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split__pow_add_085cb03a77e3
import Theorems.hex_d2.hex_17.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split_Pp__pow_73ca24d15f58
import Theorems.hex_6e.hex_4b.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split_InFN__pow_23ebe3656539
import Theorems.hex_8c.hex_8c.Thm_Formalism_MainNotions_UnusedSlot80_Split_tele
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_75.hex_6a.Thm_Formalism_MainNotions_WachCoordinates_Br_finrank_one_of_bij
import Theorems.hex_a9.hex_ed.Thm_Formalism_MainNotions_WachCoordinates_Br_map_smulA
import Theorems.hex_68.hex_a8.Thm_Formalism_MainNotions_WachCoordinates_Br_sum_letE
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_68.hex_40.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow___2514f0850fd6
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_73.hex_32.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_mem_Z1D__480100e2035b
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
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Split
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Split
theorem _root_.solution [NeZero n] (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hF1 : FirstWachFiltration W) (hEx : DDExact W)
    (hCut : CutData W) : SplitLift W := by
  intro hCA h5 A hA T₂ Y ι π hT₂ hY hses rr hK e heN heSpan heφ heγ b
  have hs : W.s = 1 := hCA.2.1
  have hp : PD.p ≠ 2 := hCA.2.2
  have hg : W.gamK = W.gam := W.gamK_eq_one hs hp
  have hπ : W.π₀ ∈ W.AΔ := ((h9 T₂ hT₂.1 hs hp).2.2 (finrank_one_of_bij hCA.1)).1.1
  have hq : qA W ∈ W.AΔ := W.AΔ.add_mem hπ (W.AΔ.natCast_mem _)
  obtain ⟨hπι, hinj, hmid⟩ := hEx T₂ Y ι π hT₂.1 hY hses
  obtain ⟨x, τ₂, m, hcut⟩ := hCut hCA h5 A hA T₂ Y ι π hT₂ hY hses rr hK e heN heSpan heφ heγ b
  have hJ := jumpsLe_of_win W A hA T₂ hT₂
  have hlt : A.h < (PD.p - 1) * A.M PD.p := arith_h PD.p A.h (by omega)
  have h1 := ((hF1 hCA A.h (A.M PD.p) hlt).1 T₂ hT₂.1 hJ).1
  set σ := A.σ PD.p with hσ
  set X := xsh W A ι x τ₂ with hX
  set cb : O := b * ((PD.p : ℕ) : O) ^ (rr + σ) with hcb
  have hpv : ∀ c ∈ A.cuts, c - ((A.len c : ℕ) : ZMod n) ∈ A.cuts := fun c hc => (hA.2.2.1 c hc).2.2.1
  have hXπ : ∀ c ∈ A.cuts,
      W.map π (X c) = cb • ((letE (c + (A.j : ZMod n)) : LetA O n) • e) := by
    intro c hc
    have hxπ := (hcut c hc).2.1
    simp only [hX, xsh]
    rw [map_sub, hπι, sub_zero, Formalism.MainNotions.WachCoordinates.Br.map_smulA, map_φpow, hxπ, φpow_smulO,
      φ_letE_e W e heφ, lA_pow_smul, smul_smul, hcb]
    congr 1; ring
  have hw : ∀ c, ∃ wc : W.DD T₂, c ∈ A.cuts → W.map ι wc =
      ((W.φD Y) ^ (A.len c - A.j)) (X (c - ((A.len c : ℕ) : ZMod n))) - lA W ^ σ • x c := by
    intro c
    by_cases hc : c ∈ A.cuts
    · have hjL : A.j ≤ A.len c := hA.2.2.2.1 c hc
      obtain ⟨wc, hwc⟩ := hmid (((W.φD Y) ^ (A.len c - A.j)) (X (c - ((A.len c : ℕ) : ZMod n))) -
          lA W ^ σ • x c) (by
        rw [map_sub, map_φpow, hXπ _ (hpv c hc), φpow_smulO, φ_letE_e W e heφ,
          Formalism.MainNotions.WachCoordinates.Br.map_smulA, (hcut c hc).2.1, lA_pow_smul, smul_smul,
          show c - ((A.len c : ℕ) : ZMod n) + (A.j : ZMod n) + ((A.len c - A.j : ℕ) : ZMod n) = c by
            rw [Nat.cast_sub hjL]; ring, hcb, sub_eq_zero]
        congr 1; ring)
      exact ⟨wc, fun _ => hwc⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose w hwι using hw
  set xt : W.DD Y := ∑ c ∈ A.cuts, ∑ k ∈ Finset.range (A.len c),
    ((W.φD Y) ^ k) (X (c - ((A.len c : ℕ) : ZMod n))) with hxt
  have hterm : ∀ c ∈ A.cuts, ∀ k : ℕ, W.map π (((W.φD Y) ^ k) (X (c - ((A.len c : ℕ) : ZMod n)))) =
      cb • ((letE (c - ((A.len c : ℕ) : ZMod n) + (k : ZMod n) + (A.j : ZMod n)) : LetA O n) • e) := by
    intro c hc k
    rw [map_φpow, hXπ _ (hpv c hc), φpow_smulO, φ_letE_e W e heφ]
    congr 3; ring
  have hxtπ : W.map π xt = cb • e := by
    calc W.map π xt = ∑ c ∈ A.cuts, ∑ k ∈ Finset.range (A.len c),
          cb • ((letE (c - ((A.len c : ℕ) : ZMod n) + (k : ZMod n) + (A.j : ZMod n)) : LetA O n) • e) := by
          rw [hxt, map_sum]
          exact Finset.sum_congr rfl fun c hc =>
            (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => hterm c hc k)
      _ = ∑ i, cb • ((letE (i + (A.j : ZMod n)) : LetA O n) • e) :=
          sum_arcs A hA (fun i => cb • ((letE (i + (A.j : ZMod n)) : LetA O n) • e))
      _ = cb • e := by
          rw [← Finset.smul_sum, ← Finset.sum_smul,
            Fintype.sum_equiv (Equiv.addRight (A.j : ZMod n)) (fun i => (letE (i + (A.j : ZMod n)) : LetA O n))
              (fun i => (letE i : LetA O n)) (fun _ => rfl), sum_letE, one_smul]
  have hφπ : W.map π (W.φD Y xt - xt) = 0 := by
    rw [map_sub, W.map_φ, hxtπ, map_smul, heφ, sub_self]
  obtain ⟨y, hy⟩ := hmid _ hφπ
  have hγπ : W.map π (W.γD Y W.gam xt - xt) = 0 := by
    rw [map_sub, W.map_γ, hxtπ, map_smul, heγ, sub_self]
  obtain ⟨z, hz⟩ := hmid _ hγπ
  have hz' : W.map ι z = W.γD Y W.gam xt - xt := hz
  have hxtΔ : ∀ δ ∈ W.DelF, W.γD Y δ xt = xt := by
    intro δ hδ
    rw [hxt, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact PhiPowers.φD_pow_Δ W Y (hcut _ (hpv c hc)).2.2.2.1 k δ hδ
  set Z : W.DD T₂ := ∑ c ∈ A.cuts, ∑ k ∈ Finset.range (A.len c),
    ((W.φD T₂) ^ k) (W.π₀ ^ A.M PD.p • m (c - ((A.len c : ℕ) : ZMod n))) with hZ
  have hιZ : W.map ι Z = W.γD Y W.gam xt - xt := by
    rw [hZ, hxt, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_φpow, ← (hcut _ (hpv c hc)).2.2.2.2.2.1, map_sub]
    have := γ_φpow W Y k (X (c - ((A.len c : ℕ) : ZMod n)))
    simp only [LocWach.γ] at this
    rw [this]
    rfl
  have hzZ : z = Z := by
    have h0 : W.map ι (z - Z) = 0 := by rw [map_sub, hz', hιZ, sub_self]
    exact sub_eq_zero.1 (hinj _ h0)
  have hzN : InFN W T₂ (W.π₀ ^ A.M PD.p) z := by
    rw [hzZ, hZ]
    exact InFN_sum W _ _ fun c hc => InFN_sum W _ _ fun k _ =>
      InFN_φpow W T₂ _ hq h1 (hcut _ (hpv c hc)).2.2.2.2.1 k
  have hyz : (y, z) ∈ W.wachCocyclesDelta T₂ := by
    rw [mem_Z1DΔ (W := W) (T := T₂)]
    refine ⟨?_, fun δ hδ => ?_, fun δ hδ => ?_⟩
    · rw [hg]
      have h0 : W.map ι (W.γD T₂ W.gam y - y - (W.φD T₂ z - z)) = 0 := by
        simp only [map_sub, W.map_γ, W.map_φ, hy, hz', W.φγ_comm]
        abel
      exact sub_eq_zero.1 (hinj _ h0)
    · have h0 : W.map ι (W.γD T₂ δ y - y) = 0 := by
        simp only [map_sub, W.map_γ, hy, ← W.φγ_comm, hxtΔ δ hδ, sub_self]
      exact sub_eq_zero.1 (hinj _ h0)
    · have hcomm : W.γD Y δ (W.γD Y W.gam xt) = W.γD Y W.gam xt := by
        rw [← W.γD_mul, mul_comm, W.γD_mul, hxtΔ δ hδ]
      have h0 : W.map ι (W.γD T₂ δ z - z) = 0 := by
        simp only [map_sub, W.map_γ, hz', hcomm, hxtΔ δ hδ, sub_self]
      exact sub_eq_zero.1 (hinj _ h0)
  have hφxt : W.φD Y xt - xt = ∑ c ∈ A.cuts, (((W.φD Y) ^ A.len c) (X (c - ((A.len c : ℕ) : ZMod n))) -
      X (c - ((A.len c : ℕ) : ZMod n))) := by
    rw [hxt, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => tele W Y _ _
  have hR : ∑ c ∈ A.cuts, (((W.φD Y) ^ A.len c) (X (c - ((A.len c : ℕ) : ZMod n))) -
      X (c - ((A.len c : ℕ) : ZMod n))) =
      ∑ c ∈ A.cuts, (((W.φD Y) ^ A.len c) (X (c - ((A.len c : ℕ) : ZMod n))) - X c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_prev A hA X]
  refine ⟨xt, y, z, w, fun c => -(lA W ^ σ • τ₂ c), hxtΔ, hxtπ, hy, hz, hyz, hzN, fun c hc => ?_, ?_⟩
  · obtain ⟨hxN, -, -, -, -, -, hW⟩ := hcut c hc
    obtain ⟨hI, hP, hTr⟩ := hW (w c) (hwι c hc)
    refine ⟨hI, hP, hTr, ((W.φD Y) ^ (A.len c - A.j)) (X (c - ((A.len c : ℕ) : ZMod n))), ?_,
      lA W ^ σ • x c, (W.Nl Y c).smul_mem _ hxN, hwι c hc⟩
    have := Pp_φpow W Y _ A.j (A.len c - A.j) (hcut _ (hpv c hc)).2.2.1
    rwa [Nat.add_sub_cancel' (hA.2.2.2.1 c hc)] at this
  · beta_reduce
    have key : W.map ι (∑ c ∈ A.cuts, (lA W ^ σ • ((W.φD T₂) ^ A.j) (w c) - -(lA W ^ σ • τ₂ c))) =
        W.map ι (lA W ^ σ • y) := by
      rw [Formalism.MainNotions.WachCoordinates.Br.map_smulA, hy, hφxt, hR, Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [map_sub, map_neg, Formalism.MainNotions.WachCoordinates.Br.map_smulA, Formalism.MainNotions.WachCoordinates.Br.map_smulA, map_φpow, hwι c hc,
        map_sub, φpow_smulA, φA_pow_lA, φpow_add, Nat.sub_add_cancel (hA.2.2.2.1 c hc)]
      simp only [hX, xsh]
      rw [smul_sub, smul_sub, smul_sub]
      abel
    exact sub_eq_zero.1 (hinj _ (by rw [map_sub, key, sub_self]))
end Formalism.MainNotions.UnusedSlot80.Split
