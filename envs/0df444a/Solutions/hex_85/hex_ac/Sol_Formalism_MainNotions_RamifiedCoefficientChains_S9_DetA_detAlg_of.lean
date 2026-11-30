-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA.detAlg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:40:14.623965+00:00
-- url     : https://prove2.me/submissions/65ccc1c7-a2d2-45e9-9d29-85fc623b0ced

import Mathlib
import Definitions.hex_11.hex_e1.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerUnitAndQFactor
import Definitions.hex_1e.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_GCoordProp
import Definitions.hex_29.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsInLetterOfEvenIndex
import Theorems.hex_e6.hex_ab.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetA_det_const
import Theorems.hex_56.hex_2b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetA_sum_mult_window
import Theorems.hex_94.hex_8e.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetA_deep_bound
import Theorems.hex_37.hex_71.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetA_jumps_in_letter_of_even_index
import Theorems.hex_da.hex_4a.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetA_qp__mem_94b1ff867d4a
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e9.hex_30.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_eta_lt
import Theorems.hex_07.hex_bc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_lift
import Theorems.hex_44.hex_53.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_multV_nonneg
import Theorems.hex_60.hex_6a.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetS_dvd_of_mul_pow
import Theorems.hex_66.hex_25.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetS_qp_unit
import Theorems.hex_59.hex_71.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetS_red_exists
import Theorems.hex_8a.hex_c1.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DetS_uniformizer_unit_and_q_factor
import Theorems.hex_00.hex_90.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_NinQ_fd_DdRE
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c4.hex_c4.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_jumps__f42f61c5043e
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD Formalism.MainNotions.RamifiedCoefficientChains.S9.DetD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA
theorem _root_.solution (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hB : Formalism.MainNotions.RamifiedCoefficientChains.Sh.BasTool W) (hDT : 11 ≤ PD.p → Formalism.MainNotions.RamifiedCoefficientChains.Sh.DetTool W)
    (hGC : Formalism.MainNotions.RamifiedCoefficientChains.S9.GCoord.GCoordProp W) : DetAlg W := by
  intro d T₁ T₂ F b S η m hS i hi e' m' u had σ Z hσ hZ0 hgN
  classical
  obtain ⟨hdom, hdvr, hfrac⟩ := hS.2.2.2.1
  have hA := hS.1
  have hT : IsCrys PD T₂.ρ := hS.2.2.2.2.2.1.2.1
  have hie : (i.val + d) % 2 = 0 := (Finset.mem_filter.mp hi).2
  have hp2 : 2 ≤ PD.p := PD.hp.two_le
  have hl0 : ((PD.p : ℕ) : O) ≠ 0 := by
    intro h0'
    have h1' : ((PD.p : ℕ) : LL) = 0 := by rw [← map_natCast (algebraMap O LL), h0', map_zero]
    have h2 := W.v_l
    rw [h1', AddValuation.map_zero] at h2
    simp at h2
  obtain ⟨hz, hπu, -⟩ := uniformizer_unit_and_q_factor W h9 hA T₂ hT hp2
  have hqpu := qp_unit W hπu
  obtain ⟨he', hm'm, hmr, hu, -, hlow⟩ := had
  obtain ⟨⟨e, he⟩, -⟩ := hB hA T₂ hT i
  obtain ⟨red, hred, hredc⟩ := red_exists W T₂ i hz hπu e he
  have hy : ∀ k, Formalism.MainNotions.LiftingTheory.qp W ^ (b i + S) • W.φD T₂ (e' k) ∈ NDl W T₂ i :=
    qpφ_mem W hE hC hQ h5 h9 hS i hie e' he'
  have hPex : ∀ k, ∃ a : Fin (finrank LL T₂.V) → PowerSeries O,
      Formalism.MainNotions.LiftingTheory.qp W ^ (b i + S) • W.φD T₂ (e' k) = ∑ m₁, Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (a m₁) • e m₁ :=
    fun k => (he.2 _ (hy k).1 (hy k).2).exists
  choose Pc hPc using hPex
  let P : Matrix (Fin (finrank LL T₂.V)) (Fin (finrank LL T₂.V)) (PowerSeries O) := fun m₁ k => Pc k m₁
  obtain ⟨τ, hτ⟩ := Formalism.MainNotions.N.Pv.LocalLengthBound.rk_lift hA.1 (W.emb i)
  obtain ⟨u0, w0, hu0, hdetP, hw0⟩ := hDT hS.2.1 hA T₂ (MiS b S η i) (hiS b S η i) hT
    (jumps_in_letter_of_even_index W hE hC hQ hS i hie) i τ hτ _ e e' he he' (b i + S) P (fun k => hPc k)
  let kk : Fin m' → ℕ := fun j => (((b i + S : ℕ) : ℤ) + u j).toNat
  let g : Fin m' → W.DD T₂ := fun j => gE W T₂ (b i + S) (kk j) e' Z (Fin.castLE hmr j)
  have hgmem : ∀ j, g j ∈ NDl W T₂ i := fun j => hgN j hmr
  let cols : Fin (finrank LL T₂.V) → ↥(NDl W T₂ i) := fun k =>
    if hk : (k : ℕ) < m' then ⟨g ⟨k, hk⟩, hgmem _⟩ else ⟨_, hy k⟩
  have hcast : ∀ (k : Fin (finrank LL T₂.V)) (hk : (k : ℕ) < m'), Fin.castLE hmr (⟨k, hk⟩ : Fin m') = k :=
    fun k hk => Fin.ext rfl
  have hQex : ∀ k, ∃ a : Fin (finrank LL T₂.V) → PowerSeries O,
      ((cols k : ↥(NDl W T₂ i)) : W.DD T₂) = ∑ l, Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W (a l) • e l :=
    fun k => (he.2 _ (cols k).2.1 (cols k).2.2).exists
  choose QQc' hQQc using hQex
  let QQc : Matrix (Fin (finrank LL T₂.V)) (Fin (finrank LL T₂.V)) (PowerSeries O) := fun l k => QQc' k l

  have hhigh : ∀ k : Fin (finrank LL T₂.V), ¬ (k : ℕ) < m' → QQc' k = Pc k := by
    intro k hk
    have h1 := hQQc k
    simp only [cols, hk, dite_false] at h1
    exact (he.2 _ (hy k).1 (hy k).2).unique h1 (hPc k)

  have hlowc : ∀ (k : Fin (finrank LL T₂.V)) (hk : (k : ℕ) < m') (l : Fin (finrank LL T₂.V)),
      (PowerSeries.X + PowerSeries.C ((PD.p : ℕ) : O)) ^ kk ⟨k, hk⟩ * QQc' k l = (P * Z) l k := by
    intro k hk l
    have h1 := hQQc k
    simp only [cols, hk, dite_true] at h1
    have hg' := hgmem ⟨k, hk⟩
    simp only [g, hcast k hk] at hg' h1
    exact hGC T₂ i (b i + S) (kk ⟨k, hk⟩) e e' he P Z (fun k' => hPc k') hz hqpu k hg'.1 hg'.2 _ h1 l
  let dd : Fin (finrank LL T₂.V) → PowerSeries O := fun k =>
    if hk : (k : ℕ) < m' then (PowerSeries.X + PowerSeries.C ((PD.p : ℕ) : O)) ^ kk ⟨k, hk⟩ else 1
  let Zext : Matrix (Fin (finrank LL T₂.V)) (Fin (finrank LL T₂.V)) (PowerSeries O) := fun l k =>
    if (k : ℕ) < m' then Z l k else (if l = k then 1 else 0)
  have hid : QQc * Matrix.diagonal dd = P * Zext := by
    ext l k
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    by_cases hk : (k : ℕ) < m'
    · simp only [QQc, dd, Zext, dif_pos hk, if_pos hk]
      rw [mul_comm, hlowc k hk l, Matrix.mul_apply]
    · simp only [QQc, dd, Zext, dif_neg hk, if_neg hk, mul_one]
      rw [hhigh k hk]
      simp [P]
  let zz : Fin (finrank LL T₂.V) → O := fun k => if (k : ℕ) < m' then ((PD.p : ℕ) : O) ^ σ else 1
  have hZext : ∀ l k, PowerSeries.constantCoeff (Zext l k) = if l = k then zz k else 0 := by
    intro l k
    by_cases hk : (k : ℕ) < m'
    · simp only [Zext, zz, if_pos hk]
      exact hZ0 l k
    · simp only [Zext, zz, if_neg hk]
      split_ifs <;> simp
  have hconst := det_const QQc P Zext dd zz hid hZext

  let κ : ℕ → ℕ := fun k => if hk : k < m' then kk ⟨k, hk⟩ else 0
  have hsumκ : ∑ k : Fin (finrank LL T₂.V), κ k = ∑ j : Fin m', kk j := by
    rw [Fin.sum_univ_eq_sum_range κ, ← Finset.sum_subset (Finset.range_subset_range.mpr hmr)
      (fun k _ hk => by rw [Finset.mem_range] at hk; simp only [κ, dif_neg hk]), Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => by simp [κ, j.2]
  have hsumσ : ∑ k : Fin (finrank LL T₂.V), (if (k : ℕ) < m' then σ else 0) = σ * m' := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < m' then σ else 0),
      ← Finset.sum_subset (Finset.range_subset_range.mpr hmr)
        (fun k _ hk => by rw [Finset.mem_range] at hk; simp only [if_neg hk]), Finset.sum_range]
    simp [Finset.sum_const, mul_comm]
  have hdd : ∏ k, PowerSeries.constantCoeff (dd k) = ((PD.p : ℕ) : O) ^ (∑ j : Fin m', kk j) := by
    rw [← hsumκ, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) < m'
    · simp only [dd, κ, dif_pos hk, map_pow, map_add, PowerSeries.constantCoeff_X,
        PowerSeries.constantCoeff_C, zero_add]
    · simp [dd, κ, dif_neg hk]
  have hzz : ∏ k, zz k = ((PD.p : ℕ) : O) ^ (σ * m') := by
    rw [← hsumσ, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) < m' <;> simp [zz, hk]
  have hPd : PowerSeries.constantCoeff P.det = PowerSeries.constantCoeff u0 * ((PD.p : ℕ) : O) ^ w0 := by
    rw [hdetP, map_mul, map_pow, map_add, PowerSeries.constantCoeff_X, zero_add, map_natCast]
  have hM0 : (Matrix.of fun l k => red (cols k) l) = QQc.map PowerSeries.constantCoeff := by
    ext l k
    simp only [Matrix.of_apply, hredc (cols k) (QQc' k) (hQQc k)]
    rfl
  rw [hdd, hzz, hPd, ← hM0, mul_assoc, ← pow_add] at hconst

  obtain ⟨hfd⟩ : Nonempty (FiniteDimensional LL ↥(DdRE PD T₂.ρ τ)) := ⟨Formalism.MainNotions.RamifiedCoefficientChains.S9.NinQ.fd_DdRE W hQ hS i τ hτ⟩
  have hηb := Formalism.MainNotions.N.Pv.LocalLengthBound.rk_eta_lt W hS i
  have hwin : JumpsInV PD T₂.ρ τ (Set.Icc (-((b i + S : ℕ) : ℤ)) (-((b i : ℕ) : ℤ)) ∪ Set.Icc (-(η : ℤ)) η) := by
    intro a ha
    have hw := Formalism.MainNotions.N.Pv.LocalLengthBound.rk_jumps₂ W hE hC hQ hS i τ hτ a ha
    unfold JumpWinS at hw
    simpa [hie] using hw
  have hwin' : JumpsInV PD T₂.ρ τ (Set.Icc (-((b i + S : ℕ) : ℤ)) η) := by
    intro a ha
    have := hwin a ha
    simp only [Set.mem_union, Set.mem_Icc] at this ⊢
    omega
  have hsum := sum_mult_window W hA.1 hQ T₂ hT i τ hτ _ _ hwin' (by omega)
  have hdeep := deep_bound (PD := PD) T₂ τ (b i) S η hηb hwin
    (fun a => Formalism.MainNotions.N.Pv.LocalLengthBound.rk_multV_nonneg (O := O) T₂ τ a) hsum
  have hw0' : (w0 : ℤ) = ((b i + S : ℕ) : ℤ) * (finrank LL T₂.V) +
      ∑ a ∈ Finset.Icc (-((b i + S : ℕ) : ℤ)) (η : ℤ), a * multV PD T₂.ρ τ a := by
    rw [hw0]; simp [MiS, hiS]
  have hkk : ∑ j : Fin m', ((kk j : ℕ) : ℤ) = ∑ j : Fin m', (((b i + S : ℕ) : ℤ) + u j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [kk]
    rw [Int.toNat_of_nonneg (by have := (hu j).1; push_cast; omega)]
  have hlow' := hlow τ hτ
  refine ⟨finrank LL T₂.V, red, hred, m', hm'm, g, hgmem, cols, fun k => ?_, ?_⟩
  · by_cases hk : (k : ℕ) < m'
    · right; exact ⟨⟨k, hk⟩, by simp [cols, hk]⟩
    · left
      simp only [cols, hk, dite_false]
      refine ⟨W.φD T₂ (e' k), Submodule.subset_span ⟨1, W.AΔ.one_mem, e' k,
        ⟨(he'.1 k).1, (he'.1 k).2⟩, by simp⟩, by simp⟩
  · by_cases hAB : (∑ j : Fin m', kk j) ≤ w0 + σ * m'
    · refine ⟨w0 + σ * m' - ∑ j : Fin m', kk j, ?_, dvd_of_mul_pow _ _ _ hl0
        (hu0.map PowerSeries.constantCoeff) _ _ hAB hconst⟩
      have h1 : ((∑ j : Fin m', kk j : ℕ) : ℤ) ≥ Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut.lowSum (PD := PD) T₂ τ (b i + S) η := by
        push_cast; rw [hkk]; exact hlow'
      have h2 : (σ : ℤ) * m' ≤ 2 * ⌊cD PD.p (hpar n b S + η)⌋₊ * m := by
        have := Nat.mul_le_mul hσ hm'm; exact_mod_cast this
      have h3 : ((w0 + σ * m' - ∑ j : Fin m', kk j : ℕ) : ℤ) =
          (w0 : ℤ) + σ * m' - ((∑ j : Fin m', kk j : ℕ) : ℤ) := by
        rw [Nat.cast_sub hAB]; push_cast; ring
      have e1 : (w0 : ℤ) - Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut.lowSum (PD := PD) T₂ τ (b i + S) η ≤
          (finrank LL T₂.V : ℤ) * S := by
        rw [hw0']; push_cast at hdeep ⊢; linarith
      have : ((w0 + σ * m' - ∑ j : Fin m', kk j : ℕ) : ℤ) ≤
          ((finrank LL T₂.V * S + 2 * ⌊cD PD.p (hpar n b S + η)⌋₊ * m : ℕ) : ℤ) := by
        rw [h3]
        have h1' : ((∑ j : Fin m', kk j : ℕ) : ℤ) ≥ Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut.lowSum (PD := PD) T₂ τ (b i + S) η := h1
        push_cast
        push_cast at h1' h2
        linarith
      exact_mod_cast this
    · refine ⟨0, Nat.zero_le _, ?_⟩
      push Not at hAB
      have hsplit : ((PD.p : ℕ) : O) ^ (∑ j : Fin m', kk j) =
          ((PD.p : ℕ) : O) ^ (∑ j : Fin m', kk j - (w0 + σ * m')) * ((PD.p : ℕ) : O) ^ (w0 + σ * m') := by
        rw [← pow_add, Nat.sub_add_cancel hAB.le]
      rw [hsplit, ← mul_assoc] at hconst
      have h4 := mul_right_cancel₀ (pow_ne_zero _ hl0) hconst
      have hunit : IsUnit (Matrix.of fun l k => red (cols k) l).det :=
        isUnit_of_mul_isUnit_left (h4 ▸ hu0.map PowerSeries.constantCoeff)
      rw [pow_zero]
      exact hunit.dvd
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA
