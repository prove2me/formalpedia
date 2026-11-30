-- Prove2me | solution 1 for GlobalTheory.LocGL.ProRadOnto.exists_proRad_fixed_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:26:12.474934+00:00
-- url     : https://prove2.me/submissions/8a0f7f2c-8087-42f1-95e9-1d74a9e9854a

import Mathlib
import Definitions.hex_37.hex_14.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInduction_aa5ea5fdca2dd31e
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsJLeviMulJPlus
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetProUnipotentRadicalFixedVectorsLift
import Theorems.hex_24.hex_21.Thm_GlobalTheory_LocGL_ProRadOnto_exists_fixed_mk_eq
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_LocGL_ProRadOnto_jMinus_contract
import Theorems.hex_87.hex_29.Thm_GlobalTheory_LocGL_IwahoriFactor_levi_plus_minus
import Theorems.hex_f4.hex_9b.Thm_GlobalTheory_LocGL_isCompact_levelPre
import Theorems.hex_5a.hex_8b.Thm_GlobalTheory_LocGL_isOpen_levelPre
import Theorems.hex_3f.hex_29.Thm_GlobalTheory_SmGL_IwahoriOnto_exists_fixed_mk_eq
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_SmGL_leviEmb_mem_normalizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix Topology Filter
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
namespace GlobalTheory.LocGL.ProRadOnto
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {α n : Type} [Fintype α] [LinearOrder α] {m : α → Type} [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n] (e : (Σ a, m a) ≃ n) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL n k) V), IsAdmissible π → ∀ y : Jacquet π (unipRad k e), y ∈ fixed (jacU e π) (leviKOne k m) → ∃ v ∈ fixed π (proRad k e), (Submodule.Quotient.mk v : Jacquet π (unipRad k e)) = y := by
  intro k _ _ _ _ α n _ _ m _ _ _ _ e V _ _ π hπ y hy
  obtain ⟨v, hv, h⟩ := ProRadOnto.exists_fixed_mk_eq hπ (isOpen_levelPre _) (isCompact_levelPre _) (leviEmb k e)
    (N := unipRad k e) (leviEmb_mem_normalizer k e) (leviKOne k m)
    (fun d hd => jLevi_le_proRad e ⟨d, hd, rfl⟩) (jMinus k e) (fun g hg => by
      obtain ⟨d, ⟨d', hd', rfl⟩, u, hu, c, hc, rfl⟩ := IwahoriFactor.levi_plus_minus e hg
      exact ⟨d', hd', u, hu.1, c, hc, rfl⟩)
    (fun U hU => by
      obtain ⟨t, ht, h⟩ := ProRadOnto.jMinus_contract e U hU
      exact ⟨t, fun d _ => ht d, h⟩) y hy
  exact ⟨v, hv, h⟩
end GlobalTheory.LocGL.ProRadOnto
