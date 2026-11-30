-- Prove2me | solution 1 for P2M_Formalism_MainNotions_SelectionLemmas_Pf_XX__polComp_7d011c08c0f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:14:19.777939+00:00
-- url     : https://prove2.me/submissions/ec169794-1c44-41d9-95f2-c23dbf935f25

import Definitions.hex_c3.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNeZeroOfResidueNeZero
import Definitions.hex_36.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SegmentReductionOfColumnWords
import Theorems.hex_97.hex_a4.Thm_Formalism_MainNotions_SelectionLemmas_Pf_plEmb_Pol
import Theorems.hex_de.hex_b7.Thm_Formalism_MainNotions_SelectionLemmas_Pf_nmEmb_Pol
import Theorems.hex_51.hex_b3.Thm_Formalism_MainNotions_SelectionLemmas_Pf_geR_mono
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_12.hex_d3.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_exists_sum_polComp
import Theorems.hex_d8.hex_fc.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_Pol_mul
import Theorems.hex_27.hex_57.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lowest_degree_compose_le
import Theorems.hex_ae.hex_9c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_polComp_mem_Pol
import Theorems.hex_b0.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_polComp_mem_supported
import Theorems.hex_59.hex_32.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_polComp_of_mem
import Theorems.hex_0b.hex_33.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_polComp_of_ne
import Theorems.hex_5b.hex_16.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_suppProj_support_subset
import Theorems.hex_ee.hex_1a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_valS_le_polComp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (O : Type) [CommRing O] (r K : ℕ) [NeZero r] [NeZero K] {n' : ℕ} [NeZero n'] (F : Frames n' r)
    (j : ℤ) (m : ℤ → ℤ) (th o : ℤ → ℝ) (β : ℤ → ℕ) {x : SegRing O r K} (hx : x ∈ XX' O r K F j m th o) :
    polComp O (r + K) β x ∈ XX' O r K F j m th o := by
  classical
  obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
  have hx2' := hx2
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · clear hx hx2 hx2'
    induction hx1 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨A, G, M, hA, hG, hc, rfl⟩ := hy
      obtain ⟨T', hT'⟩ := exists_sum_polComp O r A
      obtain ⟨T'', hT''⟩ := exists_sum_polComp O K G
      have hsum : plEmb O r K A * nmEmb O r K G = ∑ d' ∈ T', ∑ d'' ∈ T'',
          plEmb O r K (polComp O r d' A) * nmEmb O r K (polComp O K d'' G) := by
        conv_lhs => rw [hT', hT'']
        rw [map_sum, map_sum, Finset.sum_mul_sum]
      rw [hsum, map_sum]
      refine Submodule.sum_mem _ fun d' _ => ?_
      rw [map_sum]
      refine Submodule.sum_mem _ fun d'' _ => ?_
      have hP : plEmb O r K (polComp O r d' A) * nmEmb O r K (polComp O K d'' G) ∈ Pol O (r + K) (d' + d'') :=
        hom_Pol_mul O (plEmb_Pol r K (polComp_mem_Pol O r d' A)) (nmEmb_Pol r K (polComp_mem_Pol O K d'' G))
      by_cases hd : β = d' + d''
      · rw [hd, polComp_of_mem O _ _ _ hP]
        refine Submodule.subset_span ⟨_, _, M, polComp_mem_supported O r d' A _ hA,
          polComp_mem_supported O K d'' G _ hG, fun x hx hW => ?_, rfl⟩
        obtain ⟨cE, cO, cR⟩ := hc x hx hW
        exact ⟨fun he => ⟨(lowest_degree_compose_le _ _ d'' G).trans (cE he).1, (cE he).2.trans (valS_le_polComp _ _ d' A)⟩,
          fun he => ⟨(lowest_degree_compose_le _ _ d'' G).trans (cO he).1, (cO he).2.trans (valS_le_polComp _ _ d' A)⟩,
          geR_mono cR (valS_le_polComp _ _ d' A)⟩
      · rw [polComp_of_ne O _ _ _ _ hP hd]
        exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
  · rw [mem_restrictSupport_iff] at hx2 ⊢
    intro mm hmm
    exact hx2 (Finset.mem_coe.mpr (suppProj_support_subset O _ x (Finset.mem_coe.mp hmm)))
end Formalism.MainNotions.SelectionLemmas.Pf
