-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_proof_3e14886dff22
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:43:56.740684+00:00
-- url     : https://prove2.me/submissions/57ebca17-e78e-4fe3-b183-e656c3811b34

import Mathlib
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_33.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResNullForm
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_64.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageMetrics
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_be.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageDatum
import Theorems.hex_fb.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_blockMapC_N_bce3a013a499
import Theorems.hex_3b.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_blockMapC_mem_8e254b521718
import Theorems.hex_6f.hex_39.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_sameOrbit_blockMapC_c75116f364fd
import Theorems.hex_03.hex_13.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_sameOrbit_trans_a366f8d32c90
import Theorems.hex_6c.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_mem_mcPts_span_singleton_c3881038b76b
import Theorems.hex_74.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_N_injective_c23cdbd1e43c
import Theorems.hex_be.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageDatum_exists_blockBasis_e32efbf5f32a
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_7c.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isConjInvariant_fs_a2e9c634a2a2
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
open BlockImageDatum
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace BlockImageDatum
theorem _root_.solution (hA : BlockImageArith.Statement) (hI : BlockImageInverse.Statement)
    (hZ : AnResNullForm.Statement) (hMet : BlockImageMetrics.Statement) (hC : BlockImageChi.Statement) :
    BlockImageDatum.Statement := by
  intro D K _ _ ι _ Ω _ _ d
  obtain ⟨r, M, N, x, hB, hx⟩ := exists_blockBasis d.y d.k₀
  have hN := N_injective hB hx
  obtain ⟨F, e, G, dG, hF, hFx, hG, hGP, hGF, hsurj, hJ, hinj⟩ :=
    hI D K ι Ω d.y d.k₀ r M N x d.J d.arith d.birat hB hx d.R.homog d.R.nondeg
  have hFne : ∀ u ∈ mcPts (ι := GlobalTheory (Fin r)) (coordIdeal ℤ x), u ∉ mcPts (Ideal.span {F}) →
      eval u (map (Int.castRingHom ℂ) F) ≠ 0 := fun u hu hnot h0 =>
    hnot (mem_mcPts_span_singleton hu.1 h0)
  let R' : AnRes (ι := GlobalTheory (Fin r)) (coordIdeal ℤ x) (Ideal.span {F}) D :=
    { homog := ⟨{F}, fun f hf => ⟨fun _ => e, by rw [Set.mem_singleton_iff.mp hf]; exact hF⟩, rfl⟩
      nondeg := fun h => hFx (h (Ideal.subset_span (Set.mem_singleton F)))
      X := d.R.X
      A := d.R.A
      U := d.R.U
      isOpen_U := d.R.isOpen_U
      mem_U := d.R.mem_U
      lift := fun a b => blockMapC d.k₀ M (d.R.lift a b)
      holo := fun a j c => by
        have e : ((fun b => blockMapC d.k₀ M (d.R.lift a b) j) ∘ ⇑(d.R.A.chart c).symm) =
            fun v => ∑ i ∈ Finset.univ, (fun i v => (M j i : ℂ) *
              ((fun b => d.R.lift a b ⟨d.k₀, i⟩) ∘ ⇑(d.R.A.chart c).symm) v) i v := rfl
        rw [e]
        exact Finset.analyticOnNhd_fun_sum _ fun i _ => analyticOnNhd_const.mul (d.R.holo a ⟨d.k₀, i⟩ c)
      mem := fun a b hb => blockMapC_mem hB (d.R.mem a b hb)
      compat := fun a a' b hb => sameOrbit_blockMapC M (d.R.compat a a' b hb)
      surj := fun u hu hnot => by
        obtain ⟨z, hz, hzJ, hzu⟩ := hsurj u hu (hFne u hu hnot)
        obtain ⟨a, ha⟩ := d.R.surj z hz hzJ
        exact ⟨a, sameOrbit_trans (sameOrbit_blockMapC M ha) hzu⟩
      inj := fun a a' hnot hsame => by
        have hm := d.R.mem a a (d.R.mem_U a)
        have hm' := d.R.mem a' a' (d.R.mem_U a')
        have hF0 := hFne _ (blockMapC_mem hB hm) hnot
        exact d.R.inj a a' (hJ _ hm hF0) (hinj _ hm _ hm' hF0 hsame)
      null := fun j => by
        refine measure_mono_null (Set.inter_subset_inter_right _ (Set.preimage_mono fun a ha => ?_))
          (hZ D K ι (mCoordIdeal d.y) d.J d.R G dG d.arith hG hGP j)
        change eval (d.R.lift a a) (map (Int.castRingHom ℂ) G) = 0
        rw [hGF]
        exact ha.2 F (Ideal.subset_span (Set.mem_singleton F)) }
  let d' : HSMDatum D Ω (Fin r) :=
    { x := x
      m := linPullMetric N hN
      P0 := ⊥
      J := Ideal.span {F}
      R := R'
      meas := d.meas
      borel := d.borel
      dV := d.dV
      one_le := d.one_le
      arith := hA D K ι Ω d.y d.k₀ r M N x d.arith d.birat hB hx
      indep := hx
      smooth := ((hMet.1 (ι d.k₀) (Fin r) N hN ⊥).1).mono fun z hz k => by
        obtain ⟨p, hp⟩ := Function.ne_iff.mp hz
        exact ⟨p.2, by cases k; exact hp⟩
      conjInv := fun u => by
        change (fsMetric (ι d.k₀)).ρ _ = (fsMetric (ι d.k₀)).ρ _
        rw [← ProjLine.isConjInvariant_fs (fun i => ∑ j, (N i j : ℂ) * u j)]
        congr 1
        funext i
        simp [map_sum]
      normalForm_baseLattice_le_dualSpan_sup_line := bot_le
      semipos := hMet.1 (ι d.k₀) (Fin r) N hN _
      vol := d.vol }
  let d₀ : HSMBlockDatum D K ι Ω :=
    { y := d.y
      k₀ := d.k₀
      A := HermLine.ofMetrics (fun k => fsMetric (ι k)) (unitDeg d.k₀)
      P0 := ⊥
      J := d.J
      R := d.R
      meas := d.meas
      borel := d.borel
      dV := d.dV
      one_le := d.one_le
      arith := d.arith
      birat := d.birat
      deg := rfl
      conjInv := fun z => Finset.prod_congr rfl fun k _ => by
        congr 1
        exact ProjLine.isConjInvariant_fs _
      normalForm_baseLattice_le_dualSpan_sup_line := bot_le
      semipos := hMet.2 K ι d.k₀ _
      vol := d.vol }
  have hh : ∀ z ∈ mcPts (mCoordIdeal d.y), d₀.A.h z = d'.m.ρ (blockMapC d.k₀ M z) := by
    intro z hz
    change ∏ k, (fsMetric (ι k)).ρ (fun i => z ⟨k, i⟩) ^ (unitDeg d.k₀ k) =
      (fsMetric (ι d.k₀)).ρ (fun i => ∑ j, (N i j : ℂ) * blockMapC d.k₀ M z j)
    rw [Finset.prod_eq_single d.k₀ (fun k _ hk => by simp [unitDeg, hk]) (by simp)]
    simp only [unitDeg, if_true, zpow_one]
    congr 1
    funext i
    exact (blockMapC_N hB hz i).symm
  refine ⟨d₀, r, M, N, d', rfl, rfl, hB, hh, fun n => ?_⟩
  exact hC D K ι Ω d₀ r M N d' hB hh (fun g _ _ => rfl) n
end BlockImageDatum
end GroundTheory.Heights₂.Heights.HilbertSamuel
