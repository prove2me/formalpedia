-- Prove2me | solution 1 for Formalism.L2.Col.fv_f_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:02:50.307756+00:00
-- url     : https://prove2.me/submissions/316dc1ae-10ce-4445-aa72-f2dd27091874

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
variable (h : BasePi ST π)
variable (SG : Finset (Pl E)) (c₀ : DiaG E ST)
omit h
namespace Formalism.L2.Col
theorem _root_.solution (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hyU : y ∈ UAd hc n) (d : DecoSet E n ST SG)
    (hd : decoOfD n ST SG c₀ y = d) (P : ST) (z : Sp E n) (hz : z ∈ d.1.at P.1) :
    d.1.N = Formalism.UG.CS.globLat y (stdLat E n) ∧ d.1.f P z = (c₀ P).1 * redA P.1 (pullV y z (lastIdx n)) := by
  classical
  have hval : d.1 = (decoRaw ST SG y).dia c₀ := by
    rw [← hd, ← rlc_decoOf_val hc n ST SG hyU]
    rfl
  have hN : d.1.N = Formalism.UG.CS.globLat y (stdLat E n) := by rw [hval]; rfl
  refine ⟨hN, ?_⟩
  have hloc : z ∈ Formalism.HermitianLatticesTheory.localization₂ P.1.asIdeal (Formalism.UG.CS.globLat y (stdLat E n)) := by
    rw [← hN]; exact hz
  rw [hval]
  show (c₀ P).1 * (if z ∈ Formalism.HermitianLatticesTheory.localization₂ P.1.asIdeal (Formalism.UG.CS.globLat y (stdLat E n)) then
    redA P.1 (pullV y z (lastIdx n)) else 0) = _
  rw [if_pos hloc]
end Formalism.L2.Col
