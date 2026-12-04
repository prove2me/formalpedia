-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_eMjN_span_61cc33883ccd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:17:56.663213+00:00
-- url     : https://prove2.me/submissions/0299c500-9753-4e6c-954e-e319ed96f492

import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
import Definitions.hex_55.hex_9d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EMjNApply
import Theorems.hex_c2.hex_02.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eMjN_smul_108d44205ef3
import Theorems.hex_40.hex_f7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_exists_int_45b88ec8dc5f
import Theorems.hex_a3.hex_73.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eMjN_b_3679136c4e7a
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (E : EmbC D C)
variable (M : HLat D.what₂.LL) (w : D.what₂.places.Pl) (j : ℕ) (eI : I.ix j → M.ι)
variable (hb : Function.Bijective eI)
include hb
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (hM : M.L = Submodule.span (𝓞 D.what₂.LL) (Set.range M.b)) :
    Submodule.span (C.Ok (E.twI w) 1) (eMjN D C I E M w j eI '' (M.L : Set M.V)) =
      Submodule.span (C.Ok (E.twI w) 1) (Set.range (sv D C I E w j)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, hM] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨a', rfl⟩ := hb.2 a
      rw [eMjN_b D C I E M w j eI hb]
      exact Submodule.subset_span ⟨a', rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      obtain ⟨r, hr⟩ := exists_int D C E w c
      rw [← algebraMap_smul D.what₂.LL c x]
      rw [eMjN_smul D C I E M w j eI _ r x hr]
      exact Submodule.smul_mem _ _ hx
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [← eMjN_b D C I E M w j eI hb]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    rw [SetLike.mem_coe, hM]
    exact Submodule.subset_span ⟨_, rfl⟩
end Formalism.BasicNotions.Examples₂.NZ
