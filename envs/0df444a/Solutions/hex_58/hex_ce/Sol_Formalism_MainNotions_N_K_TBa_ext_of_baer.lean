-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBa.ext_of_baer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:48:42.162152+00:00
-- url     : https://prove2.me/submissions/13429ef0-c4d0-4e5c-aa72-12e858c38b9d

import Definitions.hex_8a.hex_fc.Def_Formalism_AdmissibleDesigns_YtTarget
import Definitions.hex_47.hex_00.Def_Formalism_AdmissibleDesigns_TensSubsingleton
import Definitions.hex_1e.hex_33.Def_Formalism_AdmissibleDesigns_ContOfInjY
import Theorems.hex_9e.hex_10.Thm_Formalism_MainNotions_N_K_TBa_baer_of_div
import Theorems.hex_32.hex_cf.Thm_Formalism_MainNotions_N_K_TBa_nzsd_prod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  {e : FractionRing O ≃+* LL} {Ow : Type} [CommRing Ow] [Algebra Ow LL] {eO : O ≃+* Ow}
  (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
  {Γ G : Type} [Group Γ] [Group G] (ι : G →* Γ)
  {N : Type} [AddCommGroup N] [Module O N]
include heO
namespace Formalism.MainNotions.N.K.TBa
theorem _root_.solution [IsPrincipalIdealRing O] [NoZeroSMulDivisors O N] {Q : Type} [AddCommGroup Q] [Module Ow Q]
    (hdiv : ∀ a : O, a ≠ 0 → ∀ y : Q, ∃ q : Q, eO a • q = y) (g₀ : N →+ Q)
    (hg : ∀ (a : O) (n : N), g₀ (a • n) = eO a • g₀ n) :
    ∃ φ : TrV e (MK (O := O) (N × O)) →ₗ[Ow] Q, ∀ n : N, φ (trY e (mkK (O := O) (n, (0 : O)))) = g₀ n := by
  letI : Module O Q := Module.compHom Q eO.toRingHom
  have hB : Module.Baer O Q := baer_of_div fun a ha y => hdiv a ha y
  let f : N →ₗ[O] MK (O := O) (N × O) := mkK ∘ₗ LinearMap.inl O N O
  haveI := nzsd_prod (O := O) (N := N)
  have hf : Function.Injective f := mkK_injY.comp LinearMap.inl_injective
  let g : N →ₗ[O] Q := { toFun := g₀, map_add' := g₀.map_add, map_smul' := fun a n => hg a n }
  obtain ⟨h, hh⟩ := hB.extension_property f hf g
  refine ⟨⟨⟨fun v => h (show MK (O := O) (N × O) from v), fun x y => h.map_add _ _⟩, fun c v => ?_⟩,
    fun n => LinearMap.congr_fun hh n⟩
  have hs := smul_OwY (V := MK (O := O) (N × O)) heO c (show MK (O := O) (N × O) from v)
  show h (show MK (O := O) (N × O) from (c • v)) = c • h (show MK (O := O) (N × O) from v)
  have hs' : (show MK (O := O) (N × O) from (c • v)) = eO.symm c • (show MK (O := O) (N × O) from v) := hs
  rw [hs', h.map_smul]
  show eO (eO.symm c) • h _ = _
  rw [RingEquiv.apply_symm_apply]
end Formalism.MainNotions.N.K.TBa
