-- Prove2me | solution 2 for DedekindZeta.coneSMul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:02.565601+00:00
-- url     : https://prove2.me/submissions/9c5cdbbc-3541-4d39-8a98-20a31a745930

import Mathlib
import Definitions.hex_18.hex_7e.Def_DedekindZeta_Theta
import Definitions.hex_08.hex_b6.Def_DedekindZeta_Statements
set_option autoImplicit true
open NumberField NumberField.InfinitePlace IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open Filter Finset Asymptotics Topology
open scoped Real nonZeroDivisors
open DedekindZeta
variable (K : Type*) [Field K] [NumberField K]
noncomputable section
open scoped NNReal ENNReal
open MeasureTheory NumberField.mixedEmbedding
open NumberField.Units NumberField.Units.dirichletUnitTheorem
attribute [local instance] DedekindZeta.coneMulAction
variable {K}
theorem solution (g : Multiplicative (Fin (NumberField.Units.rank K) → ℤ))
    (x : mixedEmbedding.mixedSpace K) :
    g • x = (coneUnitHom (K := K) g) • x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
