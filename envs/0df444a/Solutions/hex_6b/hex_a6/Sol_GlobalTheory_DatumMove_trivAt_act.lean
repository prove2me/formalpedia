-- Prove2me | solution 1 for GlobalTheory.DatumMove.trivAt_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:50.652489+00:00
-- url     : https://prove2.me/submissions/bd725958-eeda-4625-8f76-ab259dbf5d48

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_fe.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsEqSumIndicatorOfRightInvariant
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjectiveOfFg
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_db.hex_77.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_UnimodularStandardLattice
import Definitions.hex_ca.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixDetNotMem
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
namespace GlobalTheory.DatumMove
section Algebra
variable {O Q n : Type*} [CommRing O] [AddCommGroup Q] [Module O Q] [Fintype n] [DecidableEq n]
end Algebra
section Arith
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.RepTrivial GlobalTheory.LevelPairing
private theorem span_singleton_smul_le_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (k : R)
    (N N' : Submodule R M) : Ideal.span {k} • N ≤ N' ↔ ∀ x ∈ N, k • x ∈ N' := by
  rw [Submodule.smul_le]
  constructor
  · intro h x hx
    exact h _ (Ideal.mem_span_singleton_self _) x hx
  · intro h r hr x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [mul_smul]
    exact N'.smul_mem c (h x hx)
variable {H : Host E} {Dw : Datum H} {l : Level H}
end Arith
end GlobalTheory.DatumMove
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
open GlobalTheory GlobalTheory.DatumMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.RepTrivial GlobalTheory.LevelPairing
omit [IsCMField E]
namespace GlobalTheory.DatumMove
theorem _root_.solution {γ : Matrix (Fin n) (Fin n) E} {Λ : GenLat E n} {m : ℕ}
    (h : (actLat γ ⟨stdLat E n⟩).TrivAt m) (hΛ : Λ.TrivAt m) : (actLat γ Λ).TrivAt m := by
  obtain ⟨k1, hk1, h1, h1'⟩ := h
  obtain ⟨k2, hk2, h2, h2'⟩ := hΛ
  rw [span_singleton_smul_le_iff] at h1 h1' h2 h2'
  refine ⟨k1 * k2, Nat.Coprime.mul hk1 hk2, (span_singleton_smul_le_iff _ _ _).2 ?_, (span_singleton_smul_le_iff _ _ _).2 ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    have := h1 _ (Submodule.mem_map_of_mem (f := (Matrix.mulVecLin γ).restrictScalars (𝓞 E)) (h2 x hx))
    rw [map_smul, smul_smul] at this
    rw [Nat.cast_mul]
    exact this
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.1 (h1' y hy)
    have := Submodule.mem_map_of_mem (f := (Matrix.mulVecLin γ).restrictScalars (𝓞 E)) (h2' x hx)
    rw [map_smul, hxy, smul_smul] at this
    rw [Nat.cast_mul, mul_comm (k1 : 𝓞 E)]
    exact this
end GlobalTheory.DatumMove
