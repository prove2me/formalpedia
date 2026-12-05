-- Prove2me | solution 1 for GlobalTheory.BCT.FinPart.mem_ratFinU
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:54:46.350842+00:00
-- url     : https://prove2.me/submissions/ded122ff-69fb-4282-a966-e162357db8b9

import Mathlib
import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryFinitePartMulInjectiveRange
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Theorems.hex_e5.hex_5e.Thm_GlobalTheory_BCT_FinPart_finGL_pU
import Theorems.hex_c5.hex_1e.Thm_GlobalTheory_BCT_FinPart_mem_UE
import Theorems.hex_6e.hex_e4.Thm_GlobalTheory_BCT_FinPart_ratF_injective
import Theorems.hex_4c.hex_0d.Thm_GlobalTheory_BCT_FinPart_ratF_tw
import Theorems.hex_1f.hex_a7.Thm_GlobalTheory_BCT_FinPart_tw_pU
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
namespace GlobalTheory.CuspRep
section Corner
variable {R S T : Type}
variable [CommRing R] [CommRing S] [CommRing T] {a : ℕ}
private theorem portHelperdace74e2c642 (s : R →ₙ+* S) (p : S →+* T) (q : R →+* T) (h : ∀ x, p (s x) = q x) (g : GL (Fin a) R) :
    GeneralLinearGroup.map p (cornerGL a s g) = GeneralLinearGroup.map q g := by
  ext i j
  change p ((1 : Matrix (Fin a) (Fin a) S) i j - s ((1 : Matrix (Fin a) (Fin a) R) i j) + s (g i j)) = q (g i j)
  simp [h, Matrix.one_apply, apply_ite p, apply_ite q]
end Corner
end GlobalTheory.CuspRep
end
end


section
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
namespace GlobalTheory.CuspRep
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyComplex E]
variable {E} {a : ℕ}
omit [IsTotallyComplex E]
@[simp] private theorem portHelper4d36069081ce (k : GL (Fin a) (Af E)) : GeneralLinearGroup.map (pFin E) (finGL E a k) = k := by
  rw [finGL, GlobalTheory.CuspRep.portHelperdace74e2c642 _ _ (RingHom.id _) fun x => rfl]; rfl
end GlobalTheory.CuspRep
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
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.FinPart
open GlobalTheory.DefU.ClassFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem solution (k : finU E n) : k ∈ ratFinU E n ↔ pU k ∈ (ratF E n).range := by
  constructor
  · rintro ⟨g, -, hg⟩
    exact ⟨g, (GlobalTheory.CuspRep.portHelper4d36069081ce _).symm.trans (congrArg (GeneralLinearGroup.map (pFin E)) hg)⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, (mem_UE g).2 (ratF_injective ?_), (congrArg (finGL E n) hg).trans (finGL_pU k)⟩
    rw [ratF_tw, hg, tw_pU]
