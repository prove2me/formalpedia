-- Prove2me | solution 1 for GlobalTheory.CongOpenSmall.eventually_cong_subset
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:19:43.54125+00:00
-- url     : https://prove2.me/submissions/5977339e-a573-4ef0-90fb-89ffe75ece65

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
import Theorems.hex_38.hex_3f.Thm_GlobalTheory_CongOpenSmall_bounds_of_mem
import Theorems.hex_85.hex_5c.Thm_GlobalTheory_CongOpenSmall_exists_small_ball
import Theorems.hex_b8.hex_68.Thm_GlobalTheory_CongOpenSmall_mem_cong_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}
theorem solution (l : w.adicCompletionIntegers E) (hl : Valued.v (l : w.adicCompletion E) < 1)
    (N : Set (GL (Fin a) (w.adicCompletion E))) (hN : N ∈ 𝓝 (1 : GL (Fin a) (w.adicCompletion E))) :
    ∀ᶠ m : ℕ in atTop, (cong w a (l ^ m) : Set (GL (Fin a) (w.adicCompletion E))) ⊆ N := by
  have hpow : ∀ m : ℕ, Valued.v (((l ^ m : w.adicCompletionIntegers E)) : w.adicCompletion E) =
      Valued.v (l : w.adicCompletion E) ^ m := fun m => by
    rw [← map_pow]; rfl
  have hanti : ∀ m m' : ℕ, m ≤ m' → (cong w a (l ^ m') : Set (GL (Fin a) (w.adicCompletion E))) ⊆
      cong w a (l ^ m) := by
    intro m m' hmm g hg
    have hle : Valued.v (((l ^ m' : w.adicCompletionIntegers E)) : w.adicCompletion E) ≤
        Valued.v (((l ^ m : w.adicCompletionIntegers E)) : w.adicCompletion E) := by
      rw [hpow, hpow]; exact pow_le_pow_right_of_le_one' hl.le hmm
    exact mem_cong_of _ g fun i j =>
      ⟨(bounds_of_mem _ g hg i j).1.trans hle, (bounds_of_mem _ g hg i j).2.trans hle⟩
  let G : Filter (GL (Fin a) (w.adicCompletion E)) :=
    ⨅ m : ℕ, 𝓟 (cong w a (l ^ m) : Set (GL (Fin a) (w.adicCompletion E)))
  have hent : ∀ i j, Tendsto (fun g : GL (Fin a) (w.adicCompletion E) => (g : Matrix (Fin a) (Fin a) _) i j) G
        (𝓝 ((1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j)) ∧
      Tendsto (fun g : GL (Fin a) (w.adicCompletion E) => (↑g⁻¹ : Matrix (Fin a) (Fin a) _) i j) G
        (𝓝 ((1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j)) := by
    intro i j
    have key : ∀ s ∈ 𝓝 ((1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j), ∃ m : ℕ,
        ∀ g ∈ (cong w a (l ^ m) : Set (GL (Fin a) (w.adicCompletion E))),
          (g : Matrix (Fin a) (Fin a) _) i j ∈ s ∧ (↑g⁻¹ : Matrix (Fin a) (Fin a) _) i j ∈ s := by
      intro s hs
      obtain ⟨m, hm⟩ := exists_small_ball hs hl
      refine ⟨m, fun g hg => ?_⟩
      have hb := bounds_of_mem _ g hg i j
      rw [hpow] at hb
      exact ⟨hm _ hb.1, hm _ hb.2⟩
    constructor
    · intro s hs
      obtain ⟨m, hm⟩ := key s hs
      exact mem_iInf_of_mem m (mem_principal.2 fun g hg => (hm g hg).1)
    · intro s hs
      obtain ⟨m, hm⟩ := key s hs
      exact mem_iInf_of_mem m (mem_principal.2 fun g hg => (hm g hg).2)
  have hG : Tendsto id G (𝓝 (1 : GL (Fin a) (w.adicCompletion E))) := by
    rw [Units.isEmbedding_embedProduct.tendsto_nhds_iff]
    refine Tendsto.prodMk_nhds ?_ ?_
    · exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (hent i j).1
    · exact (MulOpposite.continuous_op.tendsto _).comp
        (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (hent i j).2)
  have hdir : Directed (· ≥ ·) fun m : ℕ => 𝓟 (cong w a (l ^ m) : Set (GL (Fin a) (w.adicCompletion E))) :=
    fun m m' => ⟨max m m', principal_mono.2 (hanti _ _ (le_max_left _ _)),
      principal_mono.2 (hanti _ _ (le_max_right _ _))⟩
  obtain ⟨m₀, hm₀⟩ := (mem_iInf_of_directed hdir _).1 (hG hN)
  filter_upwards [eventually_ge_atTop m₀] with m hm
  exact (hanti _ _ hm).trans (mem_principal.1 hm₀)
