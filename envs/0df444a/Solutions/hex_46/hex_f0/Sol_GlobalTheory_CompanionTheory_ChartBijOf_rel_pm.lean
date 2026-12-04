-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.rel_pm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:13:36.657778+00:00
-- url     : https://prove2.me/submissions/ba3747b8-9137-44d3-bb3d-378ed4c18c23

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_f3.hex_f6.Thm_CrystallineSemistableComparison_Pb_refl
import Theorems.hex_1e.hex_81.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_omMap_comp
import Theorems.hex_59.hex_1f.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_res_mem_I
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution (hH : ChartFormsCechExact) (K : Type) [Field K] [CharZero K] (A : Type) [CommRing A] [Algebra K A] (n d : ℕ)
    (hd : 0 < d) (C : ChartRings K A n d) (a : ℕ) :
    ∃ (P : PM.{0} K (Fin d)) (e : ∀ S, P.M S ≃ₗ[K] relOm K (C.I S) a),
      (∀ (S T : Finset (Fin d)) (h : S ⊆ T) (y : P.M S),
        ((e T (P.res h y) : relOm K (C.I T) a) : Om K (C.R T) a) = omMap (C.res h) a ((e S y : relOm K (C.I S) a) : Om K (C.R S) a)) ∧
      P.Ex := by
  let P : PM.{0} K (Fin d) :=
    { M := fun S => relOm K (C.I S) a
      res := fun {S T} h => GlobalTheory.CompanionTheory.SurjectionOntoH4.relMap (C.res h) (GlobalTheory.CompanionTheory.SurjectionOntoH4.res_mem_I C h) a
      res_id := fun S h y => by
        apply Subtype.ext
        change omMap (C.res h) a y.1 = y.1
        rw [show C.res h = AlgHom.id K (C.R S) from AlgHom.ext fun z => C.res_id S h z, omMap_id]
      res_comp := fun {S T U} h h' y => by
        apply Subtype.ext
        change omMap (C.res h') a (omMap (C.res h) a y.1) = omMap (C.res _) a y.1
        rw [GlobalTheory.CompanionTheory.SurjectionOntoH4.omMap_comp, show (C.res h').comp (C.res h) = C.res (h.trans h') from
          AlgHom.ext fun z => C.res_comp h h' z] }
  have hc : ∀ (S T : Finset (Fin d)) (h : S ⊆ T) (y : P.M S),
      ((LinearEquiv.refl K (P.M T) (P.res h y) : relOm K (C.I T) a) : Om K (C.R T) a) =
        omMap (C.res h) a ((LinearEquiv.refl K (P.M S) y : relOm K (C.I S) a) : Om K (C.R S) a) :=
    fun S T h y => rfl
  exact ⟨P, fun S => LinearEquiv.refl K _, hc,
    hH K A n d hd C a P (fun S => LinearEquiv.refl K _) (fun h y => hc _ _ h y)⟩
end GlobalTheory.CompanionTheory.ChartBijOf
