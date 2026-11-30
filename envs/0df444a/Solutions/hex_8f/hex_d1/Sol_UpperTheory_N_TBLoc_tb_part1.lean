-- Prove2me | solution 1 for UpperTheory.N.TBLoc.tb_part1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:35:02.130189+00:00
-- url     : https://prove2.me/submissions/6cf48c2a-e072-41d3-bf01-342cb328f971

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_e5.hex_93.Def_Development_AutomorphicArithmetic_ResidueCharacters_LenLeTorsion
import Theorems.hex_9b.hex_78.Thm_UpperTheory_N_TBLoc_ses
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N UpperTheory.N.TBLoc
open Formalism.MainNotions.LocalSituation
variable (S : Sit) [IsTopologicalRing S.LL] [IsDomain S.O] [IsPrincipalIdealRing S.O]
  (Yt : LocLat S.G S.Qp S.LL S.O) (p : Yt.V →ₗ[S.LL] S.LL) (e₀ : Yt.V) (hpe : p e₀ = 1)
  (hp : ∀ g v, p (Yt.ρ g v) = p v) (hint : ∀ v ∈ Yt.L.T, p v ∈ Set.range (algebraMap S.O S.LL))
  (he₀ : e₀ ∈ Yt.L.T) (hinj : Function.Injective (algebraMap S.O S.LL))
include hinj
namespace UpperTheory.N.TBLoc
theorem _root_.solution (E : S.Comparison₂) (hTB : TBat S E) (e M0 h0 cB : ℕ) (Ve : LocLat S.G S.Qp S.LL S.O)
    (h1 : Module.finrank S.LL Ve.V = 1)
    (hχ : ∀ g x, Ve.ρ g x = ((algebraMap S.Qp S.LL (S.PD.χ g : S.Qp))⁻¹) ^ e • x)
    (hCt : IsCrysOn S S.W.GKs Yt) (hWY : HypW S E (kerY Yt p e₀ hpe hp hint he₀) M0 h0)
    (hc : cTBY S (kerY Yt p e₀ hpe hp hint he₀) M0 h0 e ≤ cB)
    (φ : Yt.V →ₗ[S.O] (Ve.V ⧸ Ve.L.T))
    (hφ : ∀ g, ∀ y ∈ Yt.L.T, p y = 0 → φ (Yt.ρ g y) = actD Ve.L g (φ y)) :
    ((S.PD.p : S.O) ^ cB) • (fun g => φ (Yt.ρ g e₀ - e₀)) ∈ HfD S.PD Ve.L := by
  let Y := kerY Yt p e₀ hpe hp hint he₀
  let φ' : ↥Y.L.T →ₗ[S.O] (Ve.V ⧸ Ve.L.T) :=
    φ ∘ₗ ((incL S Yt p e₀ hpe hp hint he₀).restrictScalars S.O) ∘ₗ Y.L.T.subtype
  let f : S.G → ↥Y.L.T := fun g =>
    ⟨(⟨Yt.ρ g e₀ - e₀, by rw [LinearMap.mem_ker, map_sub, hp, sub_self]⟩ : ↥(LinearMap.ker p)),
      Yt.L.T.sub_mem (Yt.L.stable g e₀ he₀) he₀⟩
  have honto : ∀ z ∈ (trivZ S.G S.Qp S.LL S.O hinj).L.T,
      ∃ a : S.O, z = a • (projHom S Yt p hp hint hinj).f e₀ := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    show algebraMap S.O S.LL a = a • p e₀
    rw [hpe, Algebra.smul_def, mul_one]
  have hequiv : ∀ g y, φ' (actT Y.L g y) = actD Ve.L g (φ' y) := fun g y => hφ g _ y.2 y.1.2
  have key := hTB e M0 h0 Yt Y (trivZ S.G S.Qp S.LL S.O hinj) Ve (incHom S Yt p e₀ hpe hp hint he₀)
    (projHom S Yt p hp hint hinj) (ses S Yt p e₀ hpe hp hint he₀ hinj) (Module.finrank_self S.LL)
    (fun _ _ => rfl) h1 hχ hCt hWY e₀ he₀ honto φ' hequiv f (fun _ => rfl)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
  have hfun : (fun g => φ (Yt.ρ g e₀ - e₀)) = fun g => φ' (f g) := rfl
  rw [hd, pow_add, mul_comm, mul_smul, hfun]
  exact Submodule.smul_mem _ _ key
end UpperTheory.N.TBLoc
