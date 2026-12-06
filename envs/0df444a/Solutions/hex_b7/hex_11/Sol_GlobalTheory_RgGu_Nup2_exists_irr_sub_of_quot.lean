-- Prove2me | solution 1 for GlobalTheory.RgGu.Nup2.exists_irr_sub_of_quot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:52:01.103359+00:00
-- url     : https://prove2.me/submissions/3a9e166e-fca0-401e-a5fd-93a857598a5a

import Mathlib
import Definitions.hex_f8.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivSub
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_0a.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHolds
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_67.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_NuPairInjectivity_DerivSub
import Theorems.hex_55.hex_22.Thm_GlobalTheory_RgGu_Nup2_exists_injective_of_tensor
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_fc.hex_cc.Thm_GlobalTheory_T_levi_irreducible_tensor_decomposition
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
namespace GlobalTheory
namespace SmGL
section Transport
variable {F G H V : Type} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
end Transport
end SmGL
end GlobalTheory
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.JHMult
namespace GlobalTheory.SmGL
section General
variable {F G V W U : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
end General
end GlobalTheory.SmGL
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
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZDerivJac
open GlobalTheory GlobalTheory.RgGu GlobalTheory.RgGu.Nup2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1000000
theorem solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {n t : ℕ} {X D : Type} [AddCommGroup X]
    [Module ℂ X] [AddCommGroup D] [Module ℂ D] (T : Representation ℂ (Levi k fun a => Fin (dd n t a)) X)
    (hs : IsSmooth T) (hT : HasFiniteLength T) (R : Representation ℂ (GL (Fin n) k) D) (L : X →ₗ[ℂ] D)
    (hL : ∀ g x, L ((T.comp (iota n t) : Representation ℂ (GL (Fin n) k) X) g x) = R g (L x)) (hne : L ≠ 0) :
    ∃ (S : IrrRep (GL (Fin n) k)) (f : S.ρ.IntertwiningMap R), Function.Injective f := by
  obtain ⟨hGT, hLT⟩ := (hasFiniteLength_iff_wellFounded T).1 hT
  let P : Set (Subrepresentation T) := {B | ∃ x ∈ B, L x ≠ 0}
  have hP : P.Nonempty := by
    by_contra h
    apply hne
    ext x
    by_contra hx
    exact h ⟨⊤, x, trivial, hx⟩
  obtain ⟨B, ⟨x0, hx0B, hx0⟩, hBmin⟩ := wellFounded_lt.has_min P hP
  have hbot : ⊥ < B := by
    refine bot_lt_iff_ne_bot.2 fun h => ?_
    subst h
    have : x0 = 0 := (Submodule.mem_bot ℂ).1 hx0B
    exact hx0 (by rw [this, map_zero])
  obtain ⟨C, hCB, hCmax⟩ := wellFounded_gt.has_min {C : Subrepresentation T | C < B} ⟨⊥, hbot⟩
  have hcov : C ⋖ B := ⟨hCB, fun E hCE hEB => hCmax E hEB hCE⟩
  have hCker : ∀ x ∈ C, L x = 0 := by
    intro x hx
    by_contra h
    exact hBmin C ⟨x, hx, h⟩ hCB
  let K := C.toSubmodule.comap B.toSubmodule.subtype
  let φ : (B.toSubmodule ⧸ K) →ₗ[ℂ] D := K.liftQ (L ∘ₗ B.toSubmodule.subtype) (fun y hy => hCker y.1 hy)
  have hφ : ∀ y : B.toSubmodule, φ (Submodule.Quotient.mk y) = L y.1 := fun y => rfl
  have hZi : (subQuot B C).IsIrreducible := isIrreducible_subQuot hcov
  have hZsq : IsSubquotient (subQuot B C) T :=
    ⟨B, ⟨Submodule.mkQ _, fun _ => rfl⟩, Submodule.mkQ_surjective _⟩
  have hZs : IsSmooth (subQuot B C) := hZsq.isSmooth hs
  obtain ⟨σ, ⟨E⟩⟩ := GlobalTheory.T.levi_irreducible_tensor_decomposition hA (dd n t) (⟨_, subQuot B C, hZs, hZi⟩ : IrrRep _)
  let φ' := φ ∘ₗ E.symm.toIntertwiningMap.toLinearMap
  have hq : ∀ (g : GL (Fin (dd n t 0)) k) z, φ (subQuot B C (Pi.mulSingle 0 g) z) = R g (φ z) := by
    intro g z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact hL g y.1
  have hφ'rel : ∀ (g : GL (Fin (dd n t 0)) k) x,
      φ' ((piTensor fun a => (σ a).rep.ρ) (Pi.mulSingle 0 g) x) = R g (φ' x) := by
    intro g x
    have hE := LinearMap.congr_fun (E.symm.toIntertwiningMap.isIntertwining' (Pi.mulSingle 0 g)) x
    exact (congrArg φ hE).trans (hq g _)
  have hφ'ne : φ' ≠ 0 := by
    intro h0
    apply hx0
    have e := LinearMap.congr_fun h0 (E.toIntertwiningMap (Submodule.Quotient.mk ⟨x0, hx0B⟩))
    have e2 : E.symm.toIntertwiningMap (E.toIntertwiningMap (Submodule.Quotient.mk ⟨x0, hx0B⟩)) =
        Submodule.Quotient.mk ⟨x0, hx0B⟩ := E.toLinearEquiv.symm_apply_apply _
    have e3 : φ' (E.toIntertwiningMap (Submodule.Quotient.mk ⟨x0, hx0B⟩)) = L x0 := by
      show φ (E.symm.toIntertwiningMap _) = _
      rw [e2]
      rfl
    rw [← e3]
    exact e
  obtain ⟨f, hf⟩ := exists_injective_of_tensor (fun a => (σ a).rep.ρ) (0 : Fin 2) (σ 0).rep.irr
    (R := R) φ' hφ'rel hφ'ne
  refine ⟨(σ 0).rep, f, hf⟩
