-- Prove2me | solution 1 for P2M_UpperTheory_V_Z_Desc_W_lgAway__0b3b284e050d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T02:48:32.144533+00:00
-- url     : https://prove2.me/submissions/acd9ec84-a65d-4500-8c4f-c9ff2c89071d

import Definitions.hex_20.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_GalUnitaryT
import Definitions.hex_a3.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_SphericalTwists_LgAway
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Z.Win
open UpperTheory.Zero.LLC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Desc UpperTheory.V.Z.Desc.W
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
  {ι : Qbar l ≃+* ℂ} {r : G F Ω →* GL (Fin n) (Qbar l)} {w : HeightOneSpectrum (𝓞 F)} {σ : SmIrr (GL (Fin n) (w.adicCompletion F))}
namespace UpperTheory.V.Z.Desc.W
theorem _root_.solution (H : LocGlobT ι r w σ) (hw : ((l : ℕ) : 𝓞 F) ∉ w.asIdeal) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (rc : IrrGL (w.adicCompletion F) → WD h) (hrc : IsRecT h rc) : WDT ι r (rc (algNorm σ)) := (H A h rc hrc).1 hw
end UpperTheory.V.Z.Desc.W
