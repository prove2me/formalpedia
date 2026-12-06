-- Prove2me | solution 1 for GlobalTheory.LvT.Built.Model.exists_above_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:16:53.757976+00:00
-- url     : https://prove2.me/submissions/fb5ecd1a-e284-497d-89fd-31c31d75fcf6

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe
import Theorems.hex_3b.hex_5d.Thm_Formalism_L2_Col_DecoSet_upSet_nonempty
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok
import Theorems.hex_7d.hex_7e.Thm_GlobalTheory_Mem_Col2_tdatAt_tied
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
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
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Model
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K)))
theorem solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word)
    (hQ : ∀ w ∈ QE sel (mu : Chr X.F X.E X.K), (Pr.T u : 𝓞 X.E) ∉ w.asIdeal) (j : ℕ) (b) (P : Pr.vT u) (p : PtAt R sel mu cst u j) :
    ∃ q, Above (tdatAt sel mu cst L Tp u j) b P p q ∧ SameOffPt sel mu cst u p q ∧ q ≠ p := by
  classical
  obtain ⟨-, x, hx, hf, -⟩ := p.1.1.deco.upSet_nonempty P (moveHyp_of_ok hPr u P) (T_unif hX hPr u P).1 (T_unif hX hPr u P).2
  refine ⟨_, ⟨x, hx, hf, rfl⟩, (splitAt sel mu cst L Tp hX hPr u hQ j).off_up b p P x hx hf, fun e => ?_⟩
  have h := (tdatAt_tied sel mu cst L Tp hX hPr u hQ j).up_deco b p P x hx hf
  rw [e] at h
  have h3 : p.1.1.deco.1.f P x = if x ∈ localization₂ P.1.asIdeal (upN P.1.asIdeal p.1.1.deco.1.N x)
      then p.1.1.deco.1.f P ((Pr.T u : 𝓞 X.E) • x) else 0 := by
    have := congrFun (congrFun (congrArg Deco.f h) P) x
    simp only [Deco.up, Function.update_self] at this
    exact this
  rw [p.1.1.deco.2.f_smul P _ x (le_locP _ _ hx), Ideal.Quotient.eq_zero_iff_mem.2 (T_unif hX hPr u P).1, zero_mul, ite_self, hf] at h3
  haveI := P.1.isPrime
  exact one_ne_zero h3
