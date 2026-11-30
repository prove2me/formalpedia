-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.K8.expN_mem_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:46:24.355734+00:00
-- url     : https://prove2.me/submissions/83f5f856-30d3-4750-9e97-29039d406bb4

import Definitions.hex_4b.hex_bf.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_EvaluationExpansionAtRoot
import Definitions.hex_2b.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_LevBMemFil
import Theorems.hex_e4.hex_3f.Thm_Formalism_MainNotions_N_Ln03_K8_levB_mem_fil
import Theorems.hex_d7.hex_9d.Thm_Formalism_MainNotions_N_Ln03_K8_evaluation_expansion_at_root
import Theorems.hex_3d.hex_66.Thm_Formalism_MainNotions_N_Ln03_K8_xi_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.K8
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
    {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {c : ZMod n}
open Classical
namespace Formalism.MainNotions.N.Ln03.K8
theorem _root_.solution (hP4 : LevelMapHodgeFiltration W) (hcrys : IsCrys PD T.ρ)
    (hLb : ∀ (i : ZMod n) (ζ : LL) (x : ↥(W.N T)) (k : ℤ),
      W.levN T i ζ x k = ιV PD (LL := LL) (V := T.V) (Lb.levB T i ζ x k))
    (s : ℕ) (x : ↥(W.N T)) :
    expN Lb s T c x ∈ Xi (KsW W s) (fun i => FilD W T c s (-i)) := by
  rw [xi_iff]
  intro ζ k
  have e1 : cf (expN Lb s T c x) k = coefN Lb s T c x k := rfl
  rw [e1, coefN, evaluation_expansion_at_root]
  exact levB_mem_fil hP4 hcrys hLb s ζ x k
end Formalism.MainNotions.N.Ln03.K8
