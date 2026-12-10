-- Prove2me | solution 1 for DynApproxIdx.Main.physical_recompression_transcript_law
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T10:15:10.464385+00:00
-- url     : https://prove2.me/submissions/baa8af52-1be1-431c-91a0-98975971a523

import Definitions.hex_a3.hex_35.Def_DynApproxIdx_Main_PhysicalParseCoins
import Theorems.hex_af.hex_3f.Thm_DynApproxIdx_Main_deferred_recompression_coin_coupling
import Theorems.hex_bd.hex_58.Thm_DynApproxIdx_Main_native_lazy_recompression_side
open MeasureTheory DynApproxIdx.Main DynApproxIdx.Main.DeferredParseSides DynApproxIdx.Main.PhysicalParseCoins
open scoped ENNReal
private theorem uniformPair {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a=>(PMF.uniformOfFintype β).map (Prod.mk a))=PMF.uniformOfFintype (α×β) := by
  classical
  ext ⟨x,y⟩
  rw [PMF.bind_apply,PMF.uniformOfFintype_apply,Fintype.card_prod,Nat.cast_mul,ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
  have inner (j : α) : ((PMF.uniformOfFintype β).map (Prod.mk j)) (x,y) = if x=j then (Fintype.card β : ℝ≥0∞)⁻¹ else 0 := by
    by_cases h : x=j
    · subst j;simp [PMF.map_apply]
    · simp [PMF.map_apply,h]
  simp only [inner,PMF.uniformOfFintype_apply]
  simp [mul_ite]
private theorem paired {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α×β→γ) :
    ((PMF.uniformOfFintype α).bind fun a=>(PMF.uniformOfFintype β).map fun b=>f (a,b))=(PMF.uniformOfFintype (α×β)).map f := by
  rw [←uniformPair,PMF.map_bind]
  congr 1;funext a;rw [PMF.map_comp];rfl
private theorem uniformAcross {α β:Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e:α≃β):
    (PMF.uniformOfFintype α).map e=PMF.uniformOfFintype β:=by
  classical
  ext x
  rw [PMF.map_apply,PMF.uniformOfFintype_apply]
  have h (y:α):x=e y ↔ e.symm x=y:=by
    constructor
    · intro he;simp [he]
    · intro he;rw [←he];simp
  simp [h,Fintype.card_congr e]
private theorem fromVector (n:ℕ):
    (PMF.uniformOfFintype (Fin n→Bool)).map List.ofFn=coins n:=by
  induction n with
  | zero=>
    change (PMF.uniformOfFintype (Fin 0→Bool)).map (Function.const _ [])=PMF.pure []
    exact PMF.map_const _ _
  | succ n ih=>
    let e:(Bool×(Fin n→Bool))≃(Fin (n+1)→Bool):=Fin.consEquiv (fun _=>Bool)
    rw [←uniformAcross e,PMF.map_comp]
    have form:(List.ofFn ∘ e)=fun p=>p.1::List.ofFn p.2:=by funext p;exact List.ofFn_cons .. 
    rw [form,←paired,coins]
    congr 1;funext b
    rw [←ih,PMF.map_comp];rfl
private theorem uniformVector (n:ℕ):
    Measure.infinitePi (fun _ : Fin n=>(PMF.uniformOfFintype Bool).toMeasure)=(PMF.uniformOfFintype (Fin n→Bool)).toMeasure:=by
  rw [Measure.infinitePi_eq_pi]
  apply Measure.ext_of_singleton;intro x
  rw [Measure.pi_singleton,PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  simp [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),PMF.uniformOfFintype_apply,ENNReal.inv_pow]
private theorem wordProjection (w n:ℕ) (addr:Fin n→ℕ) (hi:Function.Injective addr) (pos:0<w):
    (DynBrooks.coinMeasure w).map (bits addr)=(PMF.uniformOfFintype (Fin n→Bool)).toMeasure:=by
  let select: (ℕ→BitVec w)→Fin n→BitVec w:=fun ω j=>ω (addr j)
  let project: (Fin n→BitVec w)→Fin n→Bool:=fun v j=>NativeLazyParseSide.low (v j)
  have disc:MeasurableSingletonClass (BitVec w):=⟨fun _=>trivial⟩
  letI:=disc
  have sm:Measurable select:=by dsimp [select];fun_prop
  have lm:Measurable (NativeLazyParseSide.low (w:=w)):=measurable_of_finite _
  have pm:Measurable project:=measurable_of_finite _
  have hword:((PMF.uniformOfFintype (BitVec w)).toMeasure).map NativeLazyParseSide.low=(PMF.uniformOfFintype Bool).toMeasure:=by
    rw [PMF.toMeasure_map _ _ lm,native_lazy_recompression_side.2 w pos]
  change (DynBrooks.coinMeasure w).map (project ∘ select)=_
  rw [←Measure.map_map pm sm]
  have head:(DynBrooks.coinMeasure w).map select=Measure.infinitePi (fun _:Fin n=>(PMF.uniformOfFintype (BitVec w)).toMeasure):=Measure.map_infinitePi_infinitePi_of_inj hi
  rw [head]
  change (Measure.infinitePi _).map (fun v i=>NativeLazyParseSide.low (v i))=_
  rw [Measure.infinitePi_map_pi _ (fun _=>lm)]
  simp only [hword,uniformVector]
theorem solution : PhysicalTranscriptLaw := by
  intro α _ _ p c n w addr unique pos enough bad
  let event:(Fin n→Bool)→Bool:=fun v=>bad (execute p c (List.ofFn v))
  have vm:Measurable (bits (w:=w) addr):=by
    apply measurable_pi_lambda;intro j
    have disc:MeasurableSingletonClass (BitVec w):=⟨fun _=>trivial⟩
    exact (measurable_of_finite (NativeLazyParseSide.low (w:=w))).comp (measurable_pi_apply (addr j))
  have em:Measurable event:=measurable_of_finite _
  have law:=wordProjection w n addr unique pos
  have value:=congrArg (fun μ:Measure (Fin n→Bool)=>(μ.map event) {true}) law
  rw [Measure.map_map em vm,Measure.map_apply (em.comp vm) (MeasurableSet.singleton _),PMF.toMeasure_map _ _ em,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)] at value
  change _=((PMF.uniformOfFintype (World α)).map (bad ∘ fun k=>inspect (overlay c k) p)) true
  rw [←PMF.map_comp,←deferred_recompression_coin_coupling.1 α p c n enough,←fromVector,PMF.map_comp,PMF.map_comp]
  exact value
