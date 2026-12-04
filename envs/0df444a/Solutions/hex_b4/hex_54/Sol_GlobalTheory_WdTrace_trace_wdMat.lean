-- Prove2me | solution 1 for GlobalTheory.WdTrace.trace_wdMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:42:53.698481+00:00
-- url     : https://prove2.me/submissions/0ac00642-c068-42de-94f5-29c143bbbae7

import Mathlib
import Definitions.hex_a2.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__LocalGlobalAboveL_e35a00980d07d265
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceRMulPowEqZero
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilTraceEqOfSameWd
import Theorems.hex_18.hex_e9.Thm_GlobalTheory_WdTrace_trace_mul_exp
import Theorems.hex_0a.hex_87.Thm_GlobalTheory_WdTrace_exists_mul_eq_smul
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WdTrace
open Polynomial IsNilpotent
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.WdTrace
theorem _root_.solution {t : Ine (F := E) A →* Multiplicative ℤ_[l]} (ht : IsTameChar t)
    {r : G E Ω →* GL n (Qbar l)} {N : Matrix n n (Qbar l)} (hN : IsMonodromy t r N) {φ : Weil h}
    (hφ : deg φ = 1) (g : Weil h) :
    (wdMat t hφ r N g).trace = (r (g : G E Ω) : Matrix n n (Qbar l)).trace := by
  obtain ⟨d, hd⟩ := exists_mul_eq_smul ht hN g
  exact trace_mul_exp hN.1 hd _
end GlobalTheory.WdTrace
