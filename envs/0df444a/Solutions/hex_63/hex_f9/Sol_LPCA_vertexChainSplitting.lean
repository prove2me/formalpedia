-- Prove2me | solution 1 for LPCA.vertexChainSplitting
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-15T00:54:35.193697+00:00
-- url     : https://prove2.me/submissions/3d29850d-e753-4740-b2e4-438606bb186c

import Definitions.hex_ae.hex_a7.Def_LPCA_Solutions_LPCA_VertexComplement_SixTwo20261211_Defs
import Definitions.hex_9e.hex_3c.Def_LPCA_Solutions_LPCA_CechGradingColimit_Defs
import Definitions.hex_45.hex_48.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_MinusOne20261025_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

/-! Lemma 2.3 (chain-level splitting of the Čech complex along a vertex).
All ingredients are published: `cechDegreeIsColimit` (the full Čech complex is the
coproduct of its homogeneous subcomplexes), `zeroDegreeComplementCechComplexIso`,
`positiveDegreeComplementCechComplexIso` (certified in `LPCA_VertexComplement.lean`,
built from `zeroDegreeCechComplexIso`/`positiveDegreeCechComplexIso` of
`LPCA_CechComplex.lean` and the term equivalences of `LPCA_VertexSplitting.lean`), and
`negativeDegreeCechComplex_isZero` (from `negativeDegreeBasis_empty`). -/

theorem solution (rank : V ↪ ℕ) (K : Complex V) (i : V) :
    Nonempty (Limits.IsColimit (cechDegreeCocone k rank K (vertexSupport i))) ∧
    ∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ),
      (c = 0 →
        Nonempty (localizedCechComplex k rank K (vertexSupport i) (extendVertexDegree i c b) ≅
          localizedCechComplex k ((complementEmbedding i).trans rank)
            (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b)) ∧
      (1 ≤ c →
        Nonempty (localizedCechComplex k rank K (vertexSupport i) (extendVertexDegree i c b) ≅
          localizedCechComplex k ((complementEmbedding i).trans rank)
            (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b)) ∧
      (c ≤ -1 →
        Limits.IsZero
          (localizedCechComplex k rank K (vertexSupport i) (extendVertexDegree i c b))) := by
  refine ⟨⟨cechDegreeIsColimit k rank K (vertexSupport i)⟩, ?_⟩
  intro c b
  have hself : extendVertexDegree i c b i = c := extendVertexDegree_self i c b
  have hcomp : extendVertexDegree i c b ∘ complementEmbedding i = b :=
    extendVertexDegree_complement i c b
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    have hz : extendVertexDegree i c b i = 0 := by rw [hself]; exact hc
    have e := zeroDegreeComplementCechComplexIso k rank K i (extendVertexDegree i c b) hz
    rw [hcomp] at e
    exact ⟨e⟩
  · intro hc
    have hp : 0 < extendVertexDegree i c b i := by rw [hself]; omega
    have e := positiveDegreeComplementCechComplexIso k rank K i (extendVertexDegree i c b) hp
    rw [hcomp] at e
    exact ⟨e⟩
  · intro hc
    have hn : extendVertexDegree i c b i < 0 := by rw [hself]; omega
    exact negativeDegreeCechComplex_isZero k rank K i (vertexSupport i)
      (extendVertexDegree i c b) (vertex_not_mem_support i) hn
