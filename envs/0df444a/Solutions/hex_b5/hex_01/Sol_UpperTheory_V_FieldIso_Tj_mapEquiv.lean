-- Prove2me | solution 1 for UpperTheory.V.FieldIso.Tj_mapEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:03:21.287487+00:00
-- url     : https://prove2.me/submissions/9931c0af-e0bf-4a80-b3e8-615410477609

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
import Theorems.hex_74.hex_9e.Thm_UpperTheory_V_FieldIso_mem_iff_mapEquiv
import Theorems.hex_3f.hex_d8.Thm_UpperTheory_V_FieldIso_mapEquiv_dGL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host Formalism.L2.Host.CT GlobalTheory.CuspRep
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.FieldIso
variable {E F : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field F] [NumberField F] [IsTotallyComplex F] {a : ℕ}
variable (j : E ≃+* F)
open GlobalTheory.LFun GlobalTheory.LFun.ConjPlace Formalism.UG GlobalTheory.PRep
variable {K K' : Type} [Field K] [Field K'] (c : K ≃+* K') {O : Subring K} {O' : Subring K'}
  (hO : ∀ x, c x ∈ O' ↔ x ∈ O)
include hO
namespace UpperTheory.V.FieldIso
theorem _root_.solution (ϖ : Kˣ) (i : ℕ) (g : GL (Fin a) K) :
    Tj ℂ a O' (c ϖ) i (Units.mapEquiv c.mapMatrix.toMulEquiv g) = Tj ℂ a O ϖ i g := by
  classical
  have hK := mem_iff_mapEquiv (a := a) c hO
  refine (Tj_apply O' (Units.map (c : K →* K') ϖ) i _).trans ?_
  rw [Tj_apply, ← mapEquiv_dGL]
  generalize (Units.mapEquiv c.mapMatrix.toMulEquiv : GL (Fin a) K ≃* GL (Fin a) K') = e at hK ⊢
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨x, hx, y, hy, H⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, e.apply_eq_iff_eq] at H
    exact ⟨x, (hK x).2 hx, y, (hK y).2 hy, H⟩
  · rintro ⟨x, hx, y, hy, H⟩
    exact ⟨_, (hK x).1 hx, _, (hK y).1 hy, by rw [H, map_mul, map_mul]⟩
end UpperTheory.V.FieldIso
