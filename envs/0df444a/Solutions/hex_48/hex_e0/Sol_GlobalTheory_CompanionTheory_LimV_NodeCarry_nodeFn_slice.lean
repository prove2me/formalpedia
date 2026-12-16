-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LimV.NodeCarry.nodeFn_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:10:11.800313+00:00
-- url     : https://prove2.me/submissions/4a59fadf-bb4c-4b16-a6b5-7ef4e034dce5

import Mathlib
import Definitions.hex_b4.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NodeFunctionLeviDecompositionStatement
import Definitions.hex_29.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunctionStatement
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_b6.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesInducedNode
import Theorems.hex_92.hex_91.Thm_GlobalTheory_CompanionTheory_LimV_NodeCarry_finGL_unip
import Theorems.hex_4e.hex_6c.Thm_GlobalTheory_CompanionTheory_LimV_NodeCarry_finGL_lev
import Theorems.hex_45.hex_ad.Thm_GlobalTheory_CompanionTheory_CTFin_IwaFin_exists_unip_lev_integral
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_20.hex_74.Thm_GlobalTheory_T_node_function_levi_decomposition
import Theorems.hex_9d.hex_36.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_lev_mul_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV GlobalTheory.CompanionTheory.LimV.NodeCarry
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N r s : ℕ}
namespace GlobalTheory.CompanionTheory.LimV.NodeCarry
theorem _root_.solution {e₁ : GA E r → ℂ} {e₂ : GA E s → ℂ} (h₁ : FlatFn e₁) (h₂ : FlatFn e₂) (k : Kinf E (r + s))
    (g : GL (Fin (r + s)) (Af E)) : ∃ p : GL (Fin r) (Af E) × GL (Fin s) (Af E), ∀ m : GA E r × GA E s,
      nodeFn e₁ e₂ (lev (Ad E) r s m * cf (r + s) k g) = e₁ (m.1 * finGL E r p.1) * e₂ (m.2 * finGL E s p.2) := by
  obtain ⟨xf, p, c, hc, hg⟩ := IwaFin.exists_unip_lev_integral E r s g
  refine ⟨p, fun m => ?_⟩
  obtain ⟨v, hv⟩ := lev_mul_unip m fun q => sFin E (xf q)
  have e1 : cf (r + s) k g = unip (fun q => sFin E (xf q)) * lev (Ad E) r s (finGL E r p.1, finGL E s p.2) *
      cf (r + s) k c := by
    rw [hg, cf, cf, map_mul _ (unip xf * _) c, ← mul_assoc, infGL_comm, mul_assoc (finGL _ _ _), map_mul, finGL_unip,
      finGL_lev]
  rw [e1, ← mul_assoc, ← mul_assoc, hv, mul_assoc (unip v), ← map_mul]
  exact GlobalTheory.T.node_function_levi_decomposition e₁ e₂ h₁ h₂ v _ k c hc
end GlobalTheory.CompanionTheory.LimV.NodeCarry
