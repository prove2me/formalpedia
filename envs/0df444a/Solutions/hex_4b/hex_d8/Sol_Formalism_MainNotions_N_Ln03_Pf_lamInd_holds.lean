-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lamInd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:16:52.489326+00:00
-- url     : https://prove2.me/submissions/bec6183b-8b92-4770-9c30-d10869f27e4a

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_02.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisCmp
import Definitions.hex_33.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasis
import Theorems.hex_04.hex_97.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_ind
import Theorems.hex_4d.hex_a8.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_lamOf_val
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_92.hex_4d.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis__pow_inj_d468e0438c5d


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
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {c : ZMod n} {ell : ℕ}
    {r : ℕ} {e : Fin r → C.V} {lam : Fin r → Dc W T c} {π' : LetA O n}
    (hP3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T π')
    (hFrac : ∀ a : LL, ∃ y o : O, algebraMap O LL y ≠ 0 ∧ algebraMap O LL y * a = algebraMap O LL o)
    (hBasis : Module.Basis (Fin r) (PowerSeries O) ↥((latOf C).N (c - (ell : ZMod n))))
    (hBasis_e : ∀ k, (hBasis k : C.V) = e k) (hLam : lam = lamOf C c ell e) :
    LinearIndependent LL lam := by
  subst hLam
  apply LinearIndependent.of_comp (DcrisL PD T.ρ (W.emb c)).subtype
  have hval : ⇑(DcrisL PD T.ρ (W.emb c)).subtype ∘ lamOf C c ell e =
      ⇑((φVB PD (LL := LL) (V := T.V)) ^ ell) ∘
        fun k => W.cmp T ⟨_, lvBasis_e_mem hBasis hBasis_e k⟩ :=
    funext fun k => lvBasis_lamOf_val hBasis hBasis_e k
  rw [hval]
  exact (lvBasis_cmp_ind hP3 hP9 hFrac hBasis hBasis_e).map' _
    (LinearMap.ker_eq_bot.2 (lvBasis_φpow_inj PD (LL := LL) (V := T.V) ell))
end Formalism.MainNotions.N.Ln03.Pf
