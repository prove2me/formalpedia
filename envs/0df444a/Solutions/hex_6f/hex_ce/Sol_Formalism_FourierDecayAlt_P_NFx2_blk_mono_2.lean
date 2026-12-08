-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx2.blk_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:15:48.186404+00:00
-- url     : https://prove2.me/submissions/80a6838e-df05-4d00-8c49-795af57fe268

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_81.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsPFSum
import Definitions.hex_4e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConnectionRaisingConstantEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (κ : (M.Ty P → ℂ) →ₐ[ℂ] A)
theorem solution {R S : M.Ty P → M.Ty P → Prop} {X : A} (hX : GlobalTheory κ R X) (hRS : ∀ τ σ, R τ σ → S τ σ) :
    GlobalTheory κ S X := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold GlobalTheory; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
