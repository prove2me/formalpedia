-- Prove2me | solution 1 for Formalism.L2.DIV.bc_local_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:56.761908+00:00
-- url     : https://prove2.me/submissions/f2633c41-e2a0-43b9-af35-542f72a33367

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7b.hex_67.Thm_Formalism_L2_Col_atW_finite
import Theorems.hex_7e.hex_c0.Thm_Formalism_L2_Col_atW_free
import Theorems.hex_90.hex_54.Thm_Formalism_L2_DIV_mem_localized_iff_mem_baseChange
import Theorems.hex_3c.hex_29.Thm_Formalism_L2_DIV_mem_localized_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
open Formalism.L2.Col
namespace Formalism.L2.DIV
theorem _root_.solution {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] (w : HeightOneSpectrum (𝓞 K)) {A : Submodule (𝓞 K) V} (hfg : A.FG) :
    ∃ (κ : Type) (_ : Fintype κ) (β : κ → V), LinearIndependent K β ∧
      ∀ x, x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal A ↔
        ∃ c : κ → K, (∀ i, c i ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K)) ∧ x = ∑ i, c i • β i := by
  have := atW_finite w hfg
  have := atW_free w hfg
  let b := Module.Free.chooseBasis (Ow w) (atW w A)
  have hli : LinearIndependent (Ow w) (fun i => ((b i : atW w A) : V)) :=
    b.linearIndependent.map' (atW w A).subtype (Submodule.ker_subtype _)
  have hliK : LinearIndependent K (fun i => ((b i : atW w A) : V)) :=
    (LinearIndependent.iff_fractionRing (Ow w) K).1 hli
  have hs : Submodule.span (Ow w) (Set.range fun i => ((b i : atW w A) : V)) = atW w A := by
    have h1 : (Set.range fun i => ((b i : atW w A) : V)) = (atW w A).subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨_, inferInstance, fun i => ((b i : atW w A) : V), hliK, fun x => ?_⟩
  have hx : x ∈ atW w A ↔ x ∈ Submodule.span (Ow w) (Set.range fun i => ((b i : atW w A) : V)) := by rw [hs]
  rw [mem_localized_iff_mem_baseChange, hx, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨fun i => algebraMap (Ow w) K (r i), fun i => (mem_localized_one_iff w _).2 ⟨r i, rfl⟩, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    choose r hr using fun i => (mem_localized_one_iff w _).1 (hc i)
    exact ⟨r, Finset.sum_congr rfl fun i _ => by rw [← hr i]; rfl⟩
end Formalism.L2.DIV
