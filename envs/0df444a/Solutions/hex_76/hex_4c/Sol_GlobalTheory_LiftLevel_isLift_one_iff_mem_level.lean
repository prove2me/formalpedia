-- Prove2me | solution 1 for GlobalTheory.LiftLevel.isLift_one_iff_mem_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:49.595575+00:00
-- url     : https://prove2.me/submissions/0b410902-2641-4a1c-aff2-e6da6442801d

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Theorems.hex_45.hex_8a.Thm_GlobalTheory_CoverHalf_squarefree_span_g
import Theorems.hex_b6.hex_e6.Thm_GlobalTheory_LiftLevel_isLift_one_iff
import Theorems.hex_20.hex_7a.Thm_GlobalTheory_LiftLevel_mem_level_iff
import Theorems.hex_66.hex_95.Thm_GlobalTheory_LiftLevel_natCast_mem_prod
import Theorems.hex_c1.hex_ce.Thm_GlobalTheory_LiftLevel_prod_le_iff
import Theorems.hex_06.hex_a2.Thm_GlobalTheory_LiftLevel_transport
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open NumberField IsDedekindDomain Module
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section Top
variable (T : CoreJ D)
private theorem portHelperabbbd81e2cda (i : Fin D.R.m) : InR D ((i : ℕ) + 1) := ⟨Nat.le_add_left _ _, i.2⟩
end Top
end Formalism.IndefR.FWT
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftLevel
set_option maxHeartbeats 1000000

theorem solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec), R.toLevCh.Is A.μ0 → TieIn T R κ v₀ → T.pb = R.C.P.pb → ∀ (i : Fin D.R.m) (σ : T.Q.c.F →+* ℂ), GoodEmb T.Q.c σ → ∀ hV : T.V ((i : ℕ) + 1) σ = Wc D i, ∀ k : GA D (Wc D i), Lev.IsLevelLift (Wc D i) (R.βW i) (R.datWp i R.triv) 1 k ↔ cast (congrArg (GA D) hV.symm) k ∈ T.Kf ((i : ℕ) + 1) σ := by
  intro D G _ _ Pl0 T0 A T _ R κ v₀ hIs ht hpb i σ hσ hV k
  obtain ⟨K', hK, hH, hk⟩ := transport hV (ht.laws.levelK _ (Formalism.IndefR.FWT.portHelperabbbd81e2cda i) σ hσ) (ht.laws.kfHalf _ (Formalism.IndefR.FWT.portHelperabbbd81e2cda i) σ hσ)
  have hMb : T.Q.l.Mb = ∏ k, (R.C.P.pb k).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) := by
    rw [← hpb]; exact ht.laws.half.2
  have hN : ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ T.Q.l.Mb := by
    rw [hMb]; exact natCast_mem_prod _
  have hsq : Squarefree T.Q.l.Mb := (GlobalTheory.CoverHalf.squarefree_span_g D).squarefree_of_dvd
    (Ideal.dvd_span_singleton.2 hN)
  rw [← hk, ← mem_level_iff (hIs.βW i) hK hH hsq T.Q.l.prod hN k,
    isLift_one_iff (R.βW i) (R.datWp i R.triv) (D.sp.W_rank _ (Nat.le_add_left _ _) i.2).le rfl k]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun PP => imp_congr_left ?_
  rw [hMb, prod_le_iff]
  exact hIs.Pg PP
