-- Prove2me | solution 1 for Formalism.L2.Ker.jetOp_coe
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T15:19:58.421626+00:00
-- url     : https://prove2.me/submissions/4b3b4c21-5fa6-4ef5-a85f-9777bcdbca1c

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
theorem solution {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ} (lam : ι → DomWeight a) (lam' : ι → DomWeight b) (n : ι → ℕ)
    (hV : JetInVV K lam lam' n) (J : (DVar ι a b →₀ ℕ) → K) (P : DIV.VV K lam) :
    ((jetOp lam lam' J n P : DIV.VV K lam') : Pol K ι b) = jetMap J n (P : Pol K ι a) := by
  have hmem : jetMap J n (P : Pol K ι a) ∈ DIV.VV K lam' := hV J P P.2
  have h := Submodule.projectionOnto_apply_left
    (Classical.choose_spec (Submodule.exists_isCompl (DIV.VV K lam'))) ⟨_, hmem⟩
  show ((retrVV K lam' (jetMap J n (P : Pol K ι a)) : DIV.VV K lam') : Pol K ι b) = _
  unfold retrVV
  exact congrArg Subtype.val h
