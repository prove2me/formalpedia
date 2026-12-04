-- Prove2me | solution 1 for Formalism.L2.Ker.notMem_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:32:23.001964+00:00
-- url     : https://prove2.me/submissions/50631c03-ad70-402c-88ca-25efcc333b69

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Host Formalism.FrobeniusOrbits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Ker
theorem _root_.solution {q q' : ℕ} (h : Nat.Coprime q q') (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) : ((q' : ℕ) : 𝓞 E) ∉ P.asIdeal := by
  intro hq'
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  apply one_notMem P
  have h1 : ((a : ℤ) : 𝓞 E) * ((q : ℕ) : 𝓞 E) + ((b : ℤ) : 𝓞 E) * ((q' : ℕ) : 𝓞 E) = 1 := by exact_mod_cast congrArg (fun z : ℤ => (z : 𝓞 E)) hab
  rw [← h1]
  exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ hq) (P.asIdeal.mul_mem_left _ hq')
end Formalism.L2.Ker
