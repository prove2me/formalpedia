-- Prove2me | solution 1 for GlobalTheory.HeightCounting.mem_maxUnramifiedSubfield_conj_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:42.392339+00:00
-- url     : https://prove2.me/submissions/2a67b915-4022-4b2e-83c1-5deb209ffeb0

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_71.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxUnramifiedSubfieldConjIff
import Theorems.hex_fe.hex_f0.Thm_GlobalTheory_HeightCounting_apply_mem_Kur

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.HeightCounting
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l) (g : GQ l) {K₁ K₂ : FinExt l} (hK : ∀ x, x ∈ K₁.1 ↔ g x ∈ K₂.1)
include hK
namespace GlobalTheory.HeightCounting
theorem _root_.solution (x : Om l) : x ∈ K0 K₁ ↔ g x ∈ K0 K₂ :=
  ⟨fun h => ⟨(hK x).1 h.1, apply_mem_Kur g h.2⟩, fun h => ⟨(hK x).2 h.1, by
    have := apply_mem_Kur g.symm h.2
    rwa [g.symm_apply_apply] at this⟩⟩
end GlobalTheory.HeightCounting
