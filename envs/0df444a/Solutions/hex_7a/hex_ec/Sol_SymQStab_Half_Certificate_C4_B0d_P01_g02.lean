-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:05:53.540275+00:00
-- url     : https://prove2.me/submissions/eea0a157-058b-49f9-8fbf-ab51b5e69c4d

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0d_sub_28_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55931281 55931281) (.lf 62018465 66693918)) (.spT (.lf 55641770 55641770) (.lf 61776677 66391684))) (.spC (.spT (.lf 55374723 55374723) (.lf 61565775 66120541)) (.spT (.lf 55128109 55128109) (.lf 61385758 65880518)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_28_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54900130 54900130) (.lf 61176111 65641129)) (.spT (.lf 54689189 54689189) (.lf 60967522 65432541))) (.spC (.spT (.lf 54493862 54493862) (.lf 60818675 65224184)) (.spT (.lf 54312875 54312875) (.lf 60670409 65046265)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_28_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54145088 54145088) (.lf 60555402 64871189)) (.spT (.lf 53989474 53989474) (.lf 60437245 64753032))) (.spC (.spT (.lf 53845107 53845107) (.lf 60319318 64576142)) (.spT (.lf 53711151 53711151) (.lf 60201622 64458446)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_28_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53586847 53586847) (.lf 60113721 64341322)) (.spT (.lf 53471508 53471508) (.lf 60025707 64253308))) (.spC (.spT (.lf 53364507 53364507) (.lf 59937950 64136241)) (.spT (.lf 53265272 53265272) (.lf 59879446 64048485)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_28_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53173281 53173281) (.lf 59826612 63967670)) (.spT (.lf 53088057 53088057) (.lf 59768216 63880076))) (.spC (.spT (.lf 53009162 53009162) (.lf 59709877 63821737)) (.spT (.lf 52936192 52936192) (.lf 59651595 63734314)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_28_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52868778 52868778) (.lf 59622582 63705358)) (.spT (.lf 52806578 52806578) (.lf 59593484 63647161))) (.spC (.spT (.lf 52749276 52749276) (.lf 59564386 63588993)) (.spT (.lf 52696581 52696581) (.lf 59535316 63559923)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_28_p6 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52648224 52648224) (.lf 59506359 63501996)) (.spT (.lf 52603954 52603954) (.lf 59477303 63472940))) (.spC (.spT (.lf 52563539 52563539) (.lf 59477303 63443898)) (.spT (.lf 52526764 52526764) (.lf 59448276 63414871)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_28_p7 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52493428 52493428) (.lf 59448276 63385857)) (.spT (.lf 52463343 52463343) (.lf 59448276 63385857))) (.spC (.spT (.lf 52436336 52436336) (.lf 59419262 63356844)) (.spT (.lf 52412244 52412244) (.lf 59419262 63327831)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_28 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 55931281 55931281) (.lf 62018465 66693918)) (.spT (.lf 55641770 55641770) (.lf 61776677 66391684))) (.spC (.spT (.lf 55374723 55374723) (.lf 61565775 66120541)) (.spT (.lf 55128109 55128109) (.lf 61385758 65880518)))) (.spC (.spC (.spT (.lf 54900130 54900130) (.lf 61176111 65641129)) (.spT (.lf 54689189 54689189) (.lf 60967522 65432541))) (.spC (.spT (.lf 54493862 54493862) (.lf 60818675 65224184)) (.spT (.lf 54312875 54312875) (.lf 60670409 65046265))))) (.spC (.spC (.spC (.spT (.lf 54145088 54145088) (.lf 60555402 64871189)) (.spT (.lf 53989474 53989474) (.lf 60437245 64753032))) (.spC (.spT (.lf 53845107 53845107) (.lf 60319318 64576142)) (.spT (.lf 53711151 53711151) (.lf 60201622 64458446)))) (.spC (.spC (.spT (.lf 53586847 53586847) (.lf 60113721 64341322)) (.spT (.lf 53471508 53471508) (.lf 60025707 64253308))) (.spC (.spT (.lf 53364507 53364507) (.lf 59937950 64136241)) (.spT (.lf 53265272 53265272) (.lf 59879446 64048485)))))) (.spC (.spC (.spC (.spC (.spT (.lf 53173281 53173281) (.lf 59826612 63967670)) (.spT (.lf 53088057 53088057) (.lf 59768216 63880076))) (.spC (.spT (.lf 53009162 53009162) (.lf 59709877 63821737)) (.spT (.lf 52936192 52936192) (.lf 59651595 63734314)))) (.spC (.spC (.spT (.lf 52868778 52868778) (.lf 59622582 63705358)) (.spT (.lf 52806578 52806578) (.lf 59593484 63647161))) (.spC (.spT (.lf 52749276 52749276) (.lf 59564386 63588993)) (.spT (.lf 52696581 52696581) (.lf 59535316 63559923))))) (.spC (.spC (.spC (.spT (.lf 52648224 52648224) (.lf 59506359 63501996)) (.spT (.lf 52603954 52603954) (.lf 59477303 63472940))) (.spC (.spT (.lf 52563539 52563539) (.lf 59477303 63443898)) (.spT (.lf 52526764 52526764) (.lf 59448276 63414871)))) (.spC (.spC (.spT (.lf 52493428 52493428) (.lf 59448276 63385857)) (.spT (.lf 52463343 52463343) (.lf 59448276 63385857))) (.spC (.spT (.lf 52436336 52436336) (.lf 59419262 63356844)) (.spT (.lf 52412244 52412244) (.lf 59419262 63327831))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B0d_sub_28_p0 c4_B0d_sub_28_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B0d_sub_28_p2 c4_B0d_sub_28_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B0d_sub_28_p4 c4_B0d_sub_28_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B0d_sub_28_p6 c4_B0d_sub_28_p7)))

private theorem c4_B0d_sub_29_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 93576855 101637054) (.lf 109888417 119665623)) (.spT (.lf 93394355 101350747) (.lf 109674105 119344155))) (.spC (.spT (.lf 93257658 101109507) (.lf 109513580 119076579)) (.spT (.lf 97029065 97029065) (.lf 109460106 118916158)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_29_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 96884472 96884472) (.lf 109406920 118809811)) (.spT (.lf 96784861 96784861) (.lf 109406920 118702968))) (.spC (.spT (.lf 93212322 100744605) (.lf 109460341 118702942)) (.spT (.lf 93303394 100727059) (.lf 109567288 118702942)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_29_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 93346731 100770017) (.lf 109618179 118754249)) (.spT (.lf 93483603 100797223) (.lf 109778910 118807826))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_29_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 93574740 100886766) (.lf 93574740 100886766)) (.lf 109885933 118914927)) (.spT (.lf 92852203 100108005) (.lf 110047056 119022343))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_29_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 93419099 100618667) (.lf 110208707 119130285)) (.spT (.spC (.lf 93556077 100753120) (.lf 93556077 100753120)) (.lf 132545248 132545248))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_29_p5 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 93739117 100878867) (.lf 93739117 100878867)) (.lf 132784230 132784230)) (.spT (.spC (.lf 93922290 101004641) (.lf 93922290 101004641)) (.lf 133032179 133032179))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_29 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 93576855 101637054) (.lf 109888417 119665623)) (.spT (.lf 93394355 101350747) (.lf 109674105 119344155))) (.spC (.spT (.lf 93257658 101109507) (.lf 109513580 119076579)) (.spT (.lf 97029065 97029065) (.lf 109460106 118916158)))) (.spC (.spC (.spT (.lf 96884472 96884472) (.lf 109406920 118809811)) (.spT (.lf 96784861 96784861) (.lf 109406920 118702968))) (.spC (.spT (.lf 93212322 100744605) (.lf 109460341 118702942)) (.spT (.lf 93303394 100727059) (.lf 109567288 118702942))))) (.spC (.spC (.spC (.spT (.lf 93346731 100770017) (.lf 109618179 118754249)) (.spT (.lf 93483603 100797223) (.lf 109778910 118807826))) (.spC (.spT (.spC (.lf 93574740 100886766) (.lf 93574740 100886766)) (.lf 109885933 118914927)) (.spT (.lf 92852203 100108005) (.lf 110047056 119022343)))) (.spC (.spC (.spT (.lf 93419099 100618667) (.lf 110208707 119130285)) (.spT (.spC (.lf 93556077 100753120) (.lf 93556077 100753120)) (.lf 132545248 132545248))) (.spC (.spT (.spC (.lf 93739117 100878867) (.lf 93739117 100878867)) (.lf 132784230 132784230)) (.spT (.spC (.lf 93922290 101004641) (.lf 93922290 101004641)) (.lf 133032179 133032179)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B0d_sub_29_p0 c4_B0d_sub_29_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B0d_sub_29_p2 c4_B0d_sub_29_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B0d_sub_29_p4 c4_B0d_sub_29_p5)))

private theorem c4_B0d_sub_30_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 173082808 191553172) (.lf 173082808 191553172)) (.lf 204189857 228243537)) (.spT (.spC (.lf 173590382 191844774) (.lf 173590382 191844774)) (.lf 204788654 228642735))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_30_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 173634137 192265458) (.lf 173634137 192265458)) (.lf 251318349 251318349)) (.spT (.spC (.lf 174399419 192807927) (.lf 174399419 192807927)) (.lf 252542241 252542241))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_30_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 175339855 193513952) (.lf 175339855 193513952)) (.lf 253855931 253855931)) (.spT (.spC (.lf 176370255 194312195) (.lf 176370255 194312195)) (.lf 255227354 255227354))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_30_p3 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.lf 176882772 194455508) (.spT (.lf 168101042 168101042) (.lf 177315460 194888196))) (.lf 256634868 256634868)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_30_p4 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 168475891 168475891) (.lf 177749166 195336042)) (.spT (.lf 168858064 168858064) (.lf 178271446 195771275))) (.lf 258063582 258063582)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_30 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 173082808 191553172) (.lf 173082808 191553172)) (.lf 204189857 228243537)) (.spT (.spC (.lf 173590382 191844774) (.lf 173590382 191844774)) (.lf 204788654 228642735))) (.spC (.spT (.spC (.lf 173634137 192265458) (.lf 173634137 192265458)) (.lf 251318349 251318349)) (.spT (.spC (.lf 174399419 192807927) (.lf 174399419 192807927)) (.lf 252542241 252542241)))) (.spC (.spC (.spT (.spC (.lf 175339855 193513952) (.lf 175339855 193513952)) (.lf 253855931 253855931)) (.spT (.spC (.lf 176370255 194312195) (.lf 176370255 194312195)) (.lf 255227354 255227354))) (.spC (.spT (.spC (.lf 176882772 194455508) (.spT (.lf 168101042 168101042) (.lf 177315460 194888196))) (.lf 256634868 256634868)) (.spT (.spC (.spT (.lf 168475891 168475891) (.lf 177749166 195336042)) (.spT (.lf 168858064 168858064) (.lf 178271446 195771275))) (.lf 258063582 258063582))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B0d_sub_30_p0 c4_B0d_sub_30_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B0d_sub_30_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B0d_sub_30_p3 c4_B0d_sub_30_p4)))

private theorem c4_B0d_sub_31_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 326815825 379095136) (.lf 326815825 379095136)) (.spC (.lf 446345687 534937867) (.lf 446345687 534937867))) (.spT (.spC (.lf 330669258 381616506) (.lf 331640862 382911978)) (.lf 452935436 541055538))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_31_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 303645867 346121992) (.lf 335057509 385386544)) (.spT (.lf 305579917 348006024) (.lf 337191633 387520668))) (.lf 459949379 547184779)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_31_p2 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 307673346 349708319) (.lf 339501623 389493666)) (.spT (.lf 309268793 351746692) (.lf 341999183 391824722))) (.lf 466507162 553432255)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_31 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 326815825 379095136) (.lf 326815825 379095136)) (.spC (.lf 446345687 534937867) (.lf 446345687 534937867))) (.spT (.spC (.lf 330669258 381616506) (.lf 331640862 382911978)) (.lf 452935436 541055538))) (.spC (.spT (.spC (.spT (.lf 303645867 346121992) (.lf 335057509 385386544)) (.spT (.lf 305579917 348006024) (.lf 337191633 387520668))) (.lf 459949379 547184779)) (.spT (.spC (.spT (.lf 307673346 349708319) (.lf 339501623 389493666)) (.spT (.lf 309268793 351746692) (.lf 341999183 391824722))) (.lf 466507162 553432255)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B0d_sub_31_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B0d_sub_31_p1 c4_B0d_sub_31_p2))

private theorem c4_B0d_sub_32_p0 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 563806818 698690967) (.lf 619461568 783382979)) (.spT (.lf 572650847 705864879) (.lf 629178613 791885392))) (.spC (.lf 846462518 1146759944) (.lf 846462518 1146759944))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_32_p1 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 581533829 716041806) (.lf 638938456 800900820)) (.spT (.lf 588165668 721611370) (.lf 649010393 810343260))) (.spC (.lf 873334344 1171940856) (.lf 873334344 1171940856))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_32 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 563806818 698690967) (.lf 619461568 783382979)) (.spT (.lf 572650847 705864879) (.lf 629178613 791885392))) (.spC (.lf 846462518 1146759944) (.lf 846462518 1146759944))) (.spT (.spC (.spT (.lf 581533829 716041806) (.lf 638938456 800900820)) (.spT (.lf 588165668 721611370) (.lf 649010393 810343260))) (.spC (.lf 873334344 1171940856) (.lf 873334344 1171940856)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B0d_sub_32_p0 c4_B0d_sub_32_p1)

theorem c4_B0d_sub_33 :
    evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1056700270 1537732097) (.lf 1161009739 1750886229)) (.spT (.lf 1090179883 1570143021) (.lf 1197794206 1785371667))) (.spC (.lf 1576669997 2723502127) (.lf 1576669997 2723502127))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 55931281 55931281) (.lf 62018465 66693918)) (.spT (.lf 55641770 55641770) (.lf 61776677 66391684))) (.spC (.spT (.lf 55374723 55374723) (.lf 61565775 66120541)) (.spT (.lf 55128109 55128109) (.lf 61385758 65880518)))) (.spC (.spC (.spT (.lf 54900130 54900130) (.lf 61176111 65641129)) (.spT (.lf 54689189 54689189) (.lf 60967522 65432541))) (.spC (.spT (.lf 54493862 54493862) (.lf 60818675 65224184)) (.spT (.lf 54312875 54312875) (.lf 60670409 65046265))))) (.spC (.spC (.spC (.spT (.lf 54145088 54145088) (.lf 60555402 64871189)) (.spT (.lf 53989474 53989474) (.lf 60437245 64753032))) (.spC (.spT (.lf 53845107 53845107) (.lf 60319318 64576142)) (.spT (.lf 53711151 53711151) (.lf 60201622 64458446)))) (.spC (.spC (.spT (.lf 53586847 53586847) (.lf 60113721 64341322)) (.spT (.lf 53471508 53471508) (.lf 60025707 64253308))) (.spC (.spT (.lf 53364507 53364507) (.lf 59937950 64136241)) (.spT (.lf 53265272 53265272) (.lf 59879446 64048485)))))) (.spC (.spC (.spC (.spC (.spT (.lf 53173281 53173281) (.lf 59826612 63967670)) (.spT (.lf 53088057 53088057) (.lf 59768216 63880076))) (.spC (.spT (.lf 53009162 53009162) (.lf 59709877 63821737)) (.spT (.lf 52936192 52936192) (.lf 59651595 63734314)))) (.spC (.spC (.spT (.lf 52868778 52868778) (.lf 59622582 63705358)) (.spT (.lf 52806578 52806578) (.lf 59593484 63647161))) (.spC (.spT (.lf 52749276 52749276) (.lf 59564386 63588993)) (.spT (.lf 52696581 52696581) (.lf 59535316 63559923))))) (.spC (.spC (.spC (.spT (.lf 52648224 52648224) (.lf 59506359 63501996)) (.spT (.lf 52603954 52603954) (.lf 59477303 63472940))) (.spC (.spT (.lf 52563539 52563539) (.lf 59477303 63443898)) (.spT (.lf 52526764 52526764) (.lf 59448276 63414871)))) (.spC (.spC (.spT (.lf 52493428 52493428) (.lf 59448276 63385857)) (.spT (.lf 52463343 52463343) (.lf 59448276 63385857))) (.spC (.spT (.lf 52436336 52436336) (.lf 59419262 63356844)) (.spT (.lf 52412244 52412244) (.lf 59419262 63327831))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 93576855 101637054) (.lf 109888417 119665623)) (.spT (.lf 93394355 101350747) (.lf 109674105 119344155))) (.spC (.spT (.lf 93257658 101109507) (.lf 109513580 119076579)) (.spT (.lf 97029065 97029065) (.lf 109460106 118916158)))) (.spC (.spC (.spT (.lf 96884472 96884472) (.lf 109406920 118809811)) (.spT (.lf 96784861 96784861) (.lf 109406920 118702968))) (.spC (.spT (.lf 93212322 100744605) (.lf 109460341 118702942)) (.spT (.lf 93303394 100727059) (.lf 109567288 118702942))))) (.spC (.spC (.spC (.spT (.lf 93346731 100770017) (.lf 109618179 118754249)) (.spT (.lf 93483603 100797223) (.lf 109778910 118807826))) (.spC (.spT (.spC (.lf 93574740 100886766) (.lf 93574740 100886766)) (.lf 109885933 118914927)) (.spT (.lf 92852203 100108005) (.lf 110047056 119022343)))) (.spC (.spC (.spT (.lf 93419099 100618667) (.lf 110208707 119130285)) (.spT (.spC (.lf 93556077 100753120) (.lf 93556077 100753120)) (.lf 132545248 132545248))) (.spC (.spT (.spC (.lf 93739117 100878867) (.lf 93739117 100878867)) (.lf 132784230 132784230)) (.spT (.spC (.lf 93922290 101004641) (.lf 93922290 101004641)) (.lf 133032179 133032179)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 173082808 191553172) (.lf 173082808 191553172)) (.lf 204189857 228243537)) (.spT (.spC (.lf 173590382 191844774) (.lf 173590382 191844774)) (.lf 204788654 228642735))) (.spC (.spT (.spC (.lf 173634137 192265458) (.lf 173634137 192265458)) (.lf 251318349 251318349)) (.spT (.spC (.lf 174399419 192807927) (.lf 174399419 192807927)) (.lf 252542241 252542241)))) (.spC (.spC (.spT (.spC (.lf 175339855 193513952) (.lf 175339855 193513952)) (.lf 253855931 253855931)) (.spT (.spC (.lf 176370255 194312195) (.lf 176370255 194312195)) (.lf 255227354 255227354))) (.spC (.spT (.spC (.lf 176882772 194455508) (.spT (.lf 168101042 168101042) (.lf 177315460 194888196))) (.lf 256634868 256634868)) (.spT (.spC (.spT (.lf 168475891 168475891) (.lf 177749166 195336042)) (.spT (.lf 168858064 168858064) (.lf 178271446 195771275))) (.lf 258063582 258063582))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 326815825 379095136) (.lf 326815825 379095136)) (.spC (.lf 446345687 534937867) (.lf 446345687 534937867))) (.spT (.spC (.lf 330669258 381616506) (.lf 331640862 382911978)) (.lf 452935436 541055538))) (.spC (.spT (.spC (.spT (.lf 303645867 346121992) (.lf 335057509 385386544)) (.spT (.lf 305579917 348006024) (.lf 337191633 387520668))) (.lf 459949379 547184779)) (.spT (.spC (.spT (.lf 307673346 349708319) (.lf 339501623 389493666)) (.spT (.lf 309268793 351746692) (.lf 341999183 391824722))) (.lf 466507162 553432255)))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 563806818 698690967) (.lf 619461568 783382979)) (.spT (.lf 572650847 705864879) (.lf 629178613 791885392))) (.spC (.lf 846462518 1146759944) (.lf 846462518 1146759944))) (.spT (.spC (.spT (.lf 581533829 716041806) (.lf 638938456 800900820)) (.spT (.lf 588165668 721611370) (.lf 649010393 810343260))) (.spC (.lf 873334344 1171940856) (.lf 873334344 1171940856)))) = true) ∧
    (evalC4Tree fn4_B0d_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1056700270 1537732097) (.lf 1161009739 1750886229)) (.spT (.lf 1090179883 1570143021) (.lf 1197794206 1785371667))) (.spC (.lf 1576669997 2723502127) (.lf 1576669997 2723502127))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) :=
  ⟨c4_B0d_sub_28, c4_B0d_sub_29, c4_B0d_sub_30, c4_B0d_sub_31, c4_B0d_sub_32, c4_B0d_sub_33, c4_B0d_bot_s0_3⟩
