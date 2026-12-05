-- Prove2me | solution 1 for GlobalTheory.BCT.FinPart.pU_finPt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:55:25.687968+00:00
-- url     : https://prove2.me/submissions/56a79216-80f4-46e1-8189-9a2c084bef31

import Definitions.hex_02.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUn
import Mathlib
import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryFinitePartMulInjectiveRange
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Theorems.hex_c5.hex_1e.Thm_GlobalTheory_BCT_FinPart_mem_UE
import Theorems.hex_4c.hex_0d.Thm_GlobalTheory_BCT_FinPart_ratF_tw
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


section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.BCT.FinPart
open GlobalTheory.DefU.ClassFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
private theorem portHelpera2e2285f7461 (g : GL (Fin n) (Af E)) (h : tw n (conjFin (cc E)) g = g) : pU (sU g h) = g := GlobalTheory.CuspRep.portHelper4d36069081ce g
end GlobalTheory.BCT.FinPart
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

theorem solution (γ : UE E n) : pU (finPt γ) = ratF E n γ.1 := by
  have h : tw n (conjFin (cc E)) (ratF E n γ.1) = ratF E n γ.1 := by rw [← ratF_tw, (mem_UE _).1 γ.2]
  have e : finPt γ = sU _ h := by
    have h1 : toSub (UA E n) (finGL E n (ratF E n γ.1)) = (sU _ h).1 := dif_pos (sU _ h).1.2
    rw [finPt, h1]
    exact dif_pos (sU _ h).2
  rw [e, GlobalTheory.BCT.FinPart.portHelpera2e2285f7461]
