-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeInd.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:59:29.205166+00:00
-- url     : https://prove2.me/submissions/fbc28cd8-f17d-4e20-809e-cf8ab0d28adf

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_Pst_BridgeInd_kw_eq_adjoin
import Theorems.hex_56.hex_ab.Thm_GlobalTheory_PlaceBridge_denseRange_embedding
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_PlaceBridge_exists_algEquiv
import Theorems.hex_bd.hex_ab.Thm_GlobalTheory_PlaceBridge_norm_eq_of_le_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O O' : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [CommRing O'] [Algebra ℤ_[l] O'] [TopologicalSpace O']
namespace GlobalTheory.Pst.BridgeInd
theorem _root_.solution [IsAlgClosure E Ω] {A : ValuationSubring Ω}
    (B : LocBridge l E Ω (Dec (F := E) A) O) (B' : LocBridge l E Ω (Dec (F := E) A) O')
    (hB : Induces B) (hB' : Induces B') :
    ∃ g : GQ l, (∀ x, g (B.j x) = B'.j x) ∧ ∀ x, x ∈ B.Kw.1 ↔ g x ∈ B'.Kw.1 := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have hd : DenseRange B.j := GlobalTheory.PlaceBridge.denseRange_embedding B.j
  obtain ⟨g, hg⟩ := GlobalTheory.PlaceBridge.exists_algEquiv B.j B'.j hd
    (GlobalTheory.PlaceBridge.norm_eq_of_le_one_iff B.j B'.j fun x => (hB x).symm.trans (hB' x))
  refine ⟨g, hg, fun x => ?_⟩
  have hm : B'.Kw.1 = B.Kw.1.map (g : Om l →ₐ[ℚ_[l]] Om l) := by
    rw [kw_eq_adjoin B, kw_eq_adjoin B', IntermediateField.adjoin_map, ← Set.range_comp]
    exact congrArg _ (congrArg Set.range (funext fun y => (hg _).symm))
  rw [hm, IntermediateField.mem_map]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = x := g.injective hyx
    exact this ▸ hy
end GlobalTheory.Pst.BridgeInd
