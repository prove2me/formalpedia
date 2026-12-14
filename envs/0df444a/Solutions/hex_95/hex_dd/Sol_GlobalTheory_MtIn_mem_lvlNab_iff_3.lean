-- Prove2me | solution 3 for GlobalTheory.MtIn.mem_lvlNab_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T08:05:09.206766+00:00
-- url     : https://prove2.me/submissions/e0dc4bb6-8440-4768-8cfa-c28749110ca1

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_4d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtLvlFormMemCutSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MtIn
theorem solution {K : Type} [Field K] [NumberField K] [StarRing K] {S : CSD K} {G₀ : Type} [Group G₀]
    [Fintype G₀] {act : Representation K G₀ S.Forms} {P : Subgroup G₀} {ψ : P →* Kˣ} (x : Fin (S.lvlDim act P ψ) → K) :
    x ∈ S.lvlNab act P ψ ↔ ∀ c, (lvlForm S act P ψ x).1 c ∈ S.Nab c := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop) | grind | aesop
