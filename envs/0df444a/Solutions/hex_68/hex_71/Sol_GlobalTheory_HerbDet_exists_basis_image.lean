-- Prove2me | solution 1 for GlobalTheory.HerbDet.exists_basis_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:09:26.155247+00:00
-- url     : https://prove2.me/submissions/843af8a1-1aea-4481-9290-3b5edb35c1f9

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_c6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankAddValuationIntegerSubmoduleEqFinrankSpanStatement
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsLatticeFactsStatement
import Definitions.hex_84.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEigenFiltrationPiecesAddValIntStatement
import Definitions.hex_f6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HerbrandDeterminantIdentityOfRelativeLength

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.HerbDet
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
variable {S : Type} [Fintype S] [DecidableEq S] {a : S → Int0 v} {N : ℕ}
  {Fil : Submodule (RS a) (Fin N → RS a)} {τ : S}
namespace GlobalTheory.HerbDet
theorem _root_.solution {ι : Type} [Fintype ι]
    (hE6 : eigSub a τ (Fin N → RS a) ⊓ LinearMap.ker (comp a N τ) = ⊥)
    (h : Basis ι (Int0 v) (eigSub a τ (Fin N → RS a))) :
    ∃ b : Basis ι (Int0 v) ((eigSub a τ (Fin N → RS a)).map (comp a N τ)),
      ∀ k, (b k : Fin N → Int0 v) = comp a N τ (h k : Fin N → RS a) := by
  have hli : LinearIndependent (Int0 v) (fun k => comp a N τ (h k : Fin N → RS a)) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    have hm : ((∑ k, w k • h k : eigSub a τ (Fin N → RS a)) : Fin N → RS a) ∈
        eigSub a τ (Fin N → RS a) ⊓ LinearMap.ker (comp a N τ) := by
      refine Submodule.mem_inf.2 ⟨Subtype.mem _, ?_⟩
      rw [LinearMap.mem_ker, Submodule.coe_sum, map_sum]
      simpa [map_smul] using hw
    rw [hE6, Submodule.mem_bot] at hm
    exact Fintype.linearIndependent_iff.1 h.linearIndependent w (Subtype.ext hm)
  have hmem : ∀ k, comp a N τ (h k : Fin N → RS a) ∈ (eigSub a τ (Fin N → RS a)).map (comp a N τ) :=
    fun k => Submodule.mem_map_of_mem (h k).2
  have hli' : LinearIndependent (Int0 v)
      (fun k => (⟨_, hmem k⟩ : (eigSub a τ (Fin N → RS a)).map (comp a N τ))) := by
    apply LinearIndependent.of_comp ((eigSub a τ (Fin N → RS a)).map (comp a N τ)).subtype
    exact hli
  refine ⟨Basis.mk hli' ?_, fun k => by rw [Basis.mk_apply]⟩
  rintro ⟨_, z, hz, rfl⟩ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨h.repr ⟨z, hz⟩, Subtype.ext ?_⟩
  have h1 := congrArg Subtype.val (h.sum_repr ⟨z, hz⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
  have h2 := congrArg (comp a N τ) h1
  simp only [map_sum, map_smul] at h2
  simpa using h2
end GlobalTheory.HerbDet
