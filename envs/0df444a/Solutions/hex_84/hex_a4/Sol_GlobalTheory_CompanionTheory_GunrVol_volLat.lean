-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GunrVol.volLat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:58:34.690375+00:00
-- url     : https://prove2.me/submissions/940d41fd-f412-4694-b134-ecbde3c5e91c

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_c3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SelfDualVol
import Definitions.hex_04.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeUnramified
import Theorems.hex_1b.hex_ce.Thm_GlobalTheory_CompanionTheory_GunrVol_BR_add
import Theorems.hex_cc.hex_0b.Thm_GlobalTheory_CompanionTheory_GunrVol_BR_mem
import Theorems.hex_4b.hex_63.Thm_GlobalTheory_CompanionTheory_GunrVol_continuous_BR
import Theorems.hex_4a.hex_c8.Thm_GlobalTheory_CompanionTheory_GunrVol_isClopen_lat
import Theorems.hex_3d.hex_a5.Thm_GlobalTheory_CompanionTheory_GunrVol_isCompact_lat
import Theorems.hex_88.hex_b1.Thm_GlobalTheory_CompanionTheory_GunrVol_mem_lat_iff
import Theorems.hex_7b.hex_1b.Thm_GlobalTheory_CompanionTheory_GunrVol_mem_of_dual
import Theorems.hex_dd.hex_96.Thm_GlobalTheory_CompanionTheory_GunrVol_scA
import Theorems.hex_67.hex_0e.Thm_GlobalTheory_CompanionTheory_GunrVol_selfDualVol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrVol
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct
open PositivityTheory.SiegelWeilFormula.Gunr
attribute [local instance] finFE isModTopA isTopRingA
theorem solution : VolLat := by
  intro F E _ _ _ _ _ σ M n d J T bs v ψv S σS ϖ ε hG μv hμ
  haveI : SecondCountableTopology (Fv F v ⊗[F] E) := scA bs v
  haveI : BorelSpace (Fv F v ⊗[F] E) := ⟨rfl⟩
  haveI : BorelSpace (Fin M → Fv F v ⊗[F] E) := Pi.borelSpace
  haveI : BorelSpace (Fin n → Fin M → Fv F v ⊗[F] E) := Pi.borelSpace
  let L : AddSubgroup (Fin n → Fin M → Fv F v ⊗[F] E) :=
    { carrier := latV (M := M) (n := n) bs v
      zero_mem' := (mem_lat_iff hG _).2 fun a i => S.zero_mem
      add_mem' := fun {X Y} hX hY => (mem_lat_iff hG _).2 fun a i =>
        S.add_mem ((mem_lat_iff hG _).1 hX a i) ((mem_lat_iff hG _).1 hY a i)
      neg_mem' := fun {X} hX => (mem_lat_iff hG _).2 fun a i =>
        S.neg_mem ((mem_lat_iff hG _).1 hX a i) }
  have hdual : ∀ Y, (∀ X ∈ L, ψv (BR (Fv F v) σ J X Y) = 1) ↔ Y ∈ L := by
    intro Y
    refine ⟨fun h => mem_of_dual hG h, fun hY X hX => hG.psi_of_mem (BR_mem hG hX hY)⟩
  show μv (L : Set (Fin n → Fin M → Fv F v ⊗[F] E)) = 1
  refine selfDualVol _ μv (fun X Y => ψv (BR (Fv F v) σ J X Y)) hμ L (isClopen_lat bs v n M).isOpen
    (isCompact_lat bs v n M) ?_ ?_ hdual
  · intro X X' Y
    simp only [BR_add, hG.psi_add]
  · intro Y
    exact hG.psi_cont.comp (continuous_BR v σ J Y)
