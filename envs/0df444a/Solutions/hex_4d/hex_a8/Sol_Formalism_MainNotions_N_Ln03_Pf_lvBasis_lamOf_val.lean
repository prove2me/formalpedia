-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lvBasis_lamOf_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:30:28.436317+00:00
-- url     : https://prove2.me/submissions/f71b9b6c-751b-48c5-ae0e-2c6122030e26

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_02.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisCmp
import Definitions.hex_33.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasis
import Theorems.hex_ce.hex_71.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_e_letter
import Theorems.hex_69.hex_d1.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis__pow_letter_c3a21007f560


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {hR : Ring9 W}
variable {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {i : ZMod n} {r : ℕ} {e : Fin r → C.V}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {c : ZMod n} {ell : ℕ}
    (hBasis : Module.Basis (Fin r) (PowerSeries O) ↥((latOf C).N (c - (ell : ZMod n))))
    (hBasis_e : ∀ k, (hBasis k : C.V) = e k) (k : Fin r) :
    ((lamOf C c ell e k : Dc W T c) : T.V ⊗[Qp] B) =
      ((φVB PD (LL := LL) (V := T.V)) ^ ell) (W.cmp T ⟨_, lvBasis_e_mem hBasis hBasis_e k⟩) := by
  have h' := lvBasis_φpow_letter _ ell (lvBasis_cmp_e_letter hBasis hBasis_e k)
  rw [sub_add_cancel] at h'
  unfold lamOf
  rw [dif_pos (lvBasis_e_mem hBasis hBasis_e k), dif_pos h']
end Formalism.MainNotions.N.Ln03.Pf
