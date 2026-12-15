-- Prove2me | solution 1 for YangMills.SpectralAudit.PVM.Data.gap_of_low_projection_null
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T09:55:24.437793+00:00
-- url     : https://prove2.me/submissions/082a1680-f85d-46f9-8c43-9e3723f3d49b

import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit
open YangMills.SpectralAudit.PVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace YangMills.SpectralAudit.PVM

namespace YangMills.SpectralAudit.PVM

lemma Data.low_projection_of_measure_zero (D : Data H) {m : ℝ}
    (z : H) (hz : D.μ (D.nonvacuum z) (Ioo 0 m) = 0) :
    D.E (Ioo 0 m) (D.nonvacuum z) = 0 := by
  exact (D.annihilates_iff (Ioo 0 m) (D.nonvacuum z)).mpr hz
end YangMills.SpectralAudit.PVM

namespace YangMills.SpectralAudit.PVM

lemma Data.nonvacuum_low_comp (D : Data H) {s : Set ℝ}
    (hs : s ⊆ Ioi 0) (z : H) :
    D.nonvacuum (D.E s z) = D.E s z := by
  have hcomp : (D.E (Ioi 0)).comp (D.E s) = D.E s := by
    rw [← D.E_inter]
    congr 1
    exact inter_eq_self_of_subset_right hs
  exact congrArg (fun F : H →L[ℂ] H => F z) hcomp
end YangMills.SpectralAudit.PVM

namespace YangMills.SpectralAudit.PVM

lemma Data.low_mem_range_nonvacuum (D : Data H) {s : Set ℝ}
    (hs : s ⊆ Ioi 0) (z : H) :
    D.E s z ∈ LinearMap.range D.nonvacuum.toLinearMap :=
  ⟨D.E s z, D.nonvacuum_low_comp hs z⟩
end YangMills.SpectralAudit.PVM

end YangMills.SpectralAudit.PVM

open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit
open YangMills.SpectralAudit.PVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem solution (D : Data H) {m : ℝ} (_hm : 0 < m)
    {𝒟 : Set H} (hdense : DenseTestFamily D 𝒟)
    (hzero : ∀ d ∈ 𝒟, D.μ (D.nonvacuum d) (Ioo 0 m) = 0) :
    GapAt D m := by
  have hsubset : D.nonvacuum '' 𝒟 ⊆ (D.E (Ioo 0 m)).ker := by
    rintro y ⟨d, hd, rfl⟩
    exact D.low_projection_of_measure_zero d (hzero d hd)
  have hclosed : IsClosed ((D.E (Ioo 0 m)).ker : Set H) :=
    ContinuousLinearMap.isClosed_ker _
  have hclosure : closure (D.nonvacuum '' 𝒟) ⊆ (D.E (Ioo 0 m)).ker :=
    closure_minimal hsubset hclosed
  have hlowrange := D.low_mem_range_nonvacuum (s := Ioo 0 m)
    (fun x hx => hx.1)
  ext z
  have hz : D.E (Ioo 0 m) (D.E (Ioo 0 m) z) = 0 :=
    hclosure (hdense (hlowrange z))
  rw [D.E_idem_apply] at hz
  exact hz
