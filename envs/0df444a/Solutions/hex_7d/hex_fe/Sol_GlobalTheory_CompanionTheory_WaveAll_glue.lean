-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveAll.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:31:43.635636+00:00
-- url     : https://prove2.me/submissions/7c492805-a1fe-4ef2-8803-78a8258d7b36

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Theorems.hex_28.hex_22.Thm_GlobalTheory_CompanionTheory_WaveAll_isOpen_GLs
import Theorems.hex_d7.hex_01.Thm_GlobalTheory_CompanionTheory_WaveAll_mul_mem_GLs
import Theorems.hex_89.hex_53.Thm_GlobalTheory_CompanionTheory_WaveAll_unitary_mem_GLs
import Theorems.hex_d2.hex_4a.Thm_GlobalTheory_CompanionTheory_WaveAll_Om_congr
import Theorems.hex_b1.hex_12.Thm_GlobalTheory_CompanionTheory_WaveAll_lg_mul_unitary
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory Matrix
open scoped ContDiff Topology
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveAll
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveAll
theorem _root_.solution (hL : LgFacts) {E : KMod n} (c : ℝ) (U : ℕ → ℝ → Mat n → E.V) (hU : ∀ N, IsWave E (U N))
    (hst : ∀ (N M : ℕ) (t : ℝ), ∀ x ∈ GLs n, lg x + c * (1 + |t|) ≤ N → lg x + c * (1 + |t|) ≤ M → U N t x = U M t x) :
    ∃ u, IsWave E u ∧ ∀ (N : ℕ) (t : ℝ), ∀ x ∈ GLs n, lg x + c * (1 + |t|) ≤ N → u t x = U N t x := by
  set l : ℝ × Mat n → ℝ := fun p => lg p.2 + c * (1 + |p.1|) with hl
  obtain ⟨u, hud⟩ : ∃ u : ℝ → Mat n → E.V, ∀ t x, u t x = U ⌈l (t, x)⌉₊ t x := ⟨_, fun _ _ => rfl⟩
  have hu : ∀ (N : ℕ) (t : ℝ), ∀ x ∈ GLs n, l (t, x) ≤ N → u t x = U N t x :=
    fun N t x hx h => (hud t x).trans (hst _ _ t x hx (Nat.le_ceil _) h)
  have hlc : ContinuousOn l (Set.univ ×ˢ GLs n) := by
    have h1 : ContinuousOn (fun p : ℝ × Mat n => lg p.2) (Set.univ ×ˢ GLs n) :=
      (hL n).2.2.2.1.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2
    exact h1.add (by fun_prop)
  let W : ℕ → Set (ℝ × Mat n) := fun N => (Set.univ ×ˢ GLs n) ∩ l ⁻¹' Set.Iio (N : ℝ)
  have hWo : ∀ N, IsOpen (W N) := fun N =>
    hlc.isOpen_inter_preimage (isOpen_univ.prod isOpen_GLs) isOpen_Iio
  have hWm : ∀ t, ∀ x ∈ GLs n, (t, x) ∈ W (⌈l (t, x)⌉₊ + 1) := fun t x hx =>
    ⟨⟨trivial, hx⟩, by
      have := Nat.le_ceil (l (t, x))
      simp only [Set.mem_preimage, Set.mem_Iio]
      push_cast
      linarith⟩
  have hWu : ∀ N, ∀ p ∈ W N, Function.uncurry u p = Function.uncurry (U N) p := fun N p hp =>
    hu N p.1 p.2 hp.1.2 (le_of_lt hp.2)
  have hsm : ContDiffOn ℝ ∞ (Function.uncurry u) (Set.univ ×ˢ GLs n) := by
    rintro ⟨t, x⟩ ⟨-, hx⟩
    have hm := hWm t x hx
    refine ((hU _).1 (t, x) ⟨trivial, hx⟩).congr_of_eventuallyEq ?_ (hWu _ _ hm)
    exact Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds ((hWo _).mem_nhds hm)) fun p hp => hWu _ p hp

  have hSo : ∀ (N : ℕ) (t : ℝ), IsOpen ((fun x : Mat n => (t, x)) ⁻¹' W N) := fun N t =>
    (hWo N).preimage (by fun_prop)
  have hTo : ∀ (N : ℕ) (g : Mat n), IsOpen ((fun s : ℝ => (s, g)) ⁻¹' W N) := fun N g =>
    (hWo N).preimage (by fun_prop)
  have hline : ∀ (t : ℝ), ∀ g ∈ GLs n, (fun s => u s g) =ᶠ[𝓝 t] fun s => U (⌈l (t, g)⌉₊ + 1) s g := fun t g hg =>
    Filter.eventuallyEq_of_mem ((hTo _ g).mem_nhds (hWm t g hg)) fun s hs => hWu _ (s, g) hs
  refine ⟨u, ⟨hsm, fun t => ⟨?_, ?_⟩, fun t g hg => ?_, fun g hg => ?_⟩, fun N t x hx h => hu N t x hx h⟩
  · have h : ContDiffOn ℝ ∞ (Function.uncurry u ∘ fun x : Mat n => (t, x)) (GLs n) :=
      hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨trivial, hx⟩
    exact h
  · intro g hg k
    have hk : g * k.1 ∈ GLs n := mul_mem_GLs hg (unitary_mem_GLs k)
    have e : l (t, g * k.1) = l (t, g) := by simp only [hl, lg_mul_unitary hL hg k]
    rw [hu _ t g hg (Nat.le_ceil _), hu ⌈l (t, g)⌉₊ t _ hk (by rw [e]; exact Nat.le_ceil _)]
    exact ((hU _).2.1 t).2 g hg k
  · have hS := hSo (⌈l (t, g)⌉₊ + 1) t
    have h1 : Set.EqOn (u t) (U (⌈l (t, g)⌉₊ + 1) t) ((fun x : Mat n => (t, x)) ⁻¹' W (⌈l (t, g)⌉₊ + 1)) :=
      fun x hx => hWu _ (t, x) hx
    rw [(hline t g hg).iteratedDeriv_eq, (hU _).2.2.1 t g hg]
    exact (Om_congr hS h1 (hWm t g hg)).symm
  · rw [(hline 0 g hg).deriv_eq]
    exact (hU _).2.2.2 g hg
end GlobalTheory.CompanionTheory.WaveAll
