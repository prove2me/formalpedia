-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:50.398564+00:00
-- url     : https://prove2.me/submissions/aad27a70-faae-4461-b977-c640d5da837c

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_14_p0 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9312862 22166459) (.lf 12163738 29008562)) (.spT (.lf 9276554 22050868) (.lf 12116316 28866296))) (.spC (.spT (.lf 9249447 21834804) (.lf 12080911 28724699)) (.spT (.lf 9119373 21626354) (.lf 12033812 28583401)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p1 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8998804 21505612) (.lf 11998406 28442190)) (.spT (.lf 8963721 21392323) (.lf 11951628 28301858))) (.spC (.spT (.lf 8937528 21284444) (.lf 11916704 28173789)) (.spT (.lf 8902684 21171926) (.lf 11870245 28034412)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p2 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8877164 21065976) (.lf 11836219 27908790)) (.spT (.lf 8851208 20970622) (.lf 11801610 27793428))) (.spC (.spT (.lf 8825335 20772128) (.lf 11767114 27666922)) (.spT (.lf 8790895 20672754) (.lf 11721193 27540640)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p3 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8773900 20583745) (.lf 11698533 27438354)) (.spT (.lf 8739694 20394007) (.lf 11652925 27312931))) (.spC (.spT (.lf 8631730 20282302) (.lf 11630121 27187686)) (.spT (.lf 8688584 20207205) (.lf 11584779 27085668)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p4 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8672360 20100676) (.lf 11563147 26966295)) (.spT (.lf 8647002 20019320) (.lf 11529336 26864864))) (.spC (.spT (.lf 8621686 19938074) (.lf 11495581 26763575)) (.spT (.lf 8417359 19666806) (.lf 11461935 26651423)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p5 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 8400725 19590413) (.lf 11439285 26561228)) (.spT (.lf 8376138 19504793) (.lf 11405804 26455205))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p6 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 8359842 19435004) (.lf 8359842 19435004)) (.lf 11383614 26371894)) (.spT (.spC (.lf 8335398 19344336) (.spT (.lf 6857663 15858429) (.lf 8359818 19319916))) (.lf 11350329 26260942))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p7 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6844513 15819911) (.lf 8343787 19274761)) (.spT (.lf 6831184 15777893) (.lf 8327538 19226014))) (.lf 11328564 26161855)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p8 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6814539 15736593) (.lf 8307247 19176312)) (.spT (.lf 6804566 15692999) (.lf 8295090 19127685))) (.lf 11300960 26079044)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p9 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6726583 15590502) (.lf 8278871 19083151)) (.spT (.lf 6713445 15548815) (.lf 8262701 19034642))) (.lf 11273356 25985192)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p10 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6764772 15513467) (.lf 8246579 18992493)) (.spT (.lf 6758153 15468457) (.lf 8238510 18944079))) (.lf 11251359 25897204)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p11 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6712943 15424021) (.lf 8222552 18892910)) (.spT (.lf 6731862 15398627) (.lf 8206461 18860727))) (.lf 11218578 25809686)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p12 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6686733 15349150) (.lf 8190448 18804495)) (.spT (.lf 6641691 15259943) (.lf 8174388 18772376))) (.lf 11196688 25722126)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p13 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6660600 15272734) (.lf 8158438 18714575)) (.spT (.lf 6622220 15180383) (.lf 8150424 18682519))) (.lf 11174840 25634737)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_14_p14 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6602799 15143900) (.lf 8126522 18635765)) (.spT (.lf 6596301 15107344) (.lf 8118524 18595772))) (.lf 11153036 25558421)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_14 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 9312862 22166459) (.lf 12163738 29008562)) (.spT (.lf 9276554 22050868) (.lf 12116316 28866296))) (.spC (.spT (.lf 9249447 21834804) (.lf 12080911 28724699)) (.spT (.lf 9119373 21626354) (.lf 12033812 28583401)))) (.spC (.spC (.spT (.lf 8998804 21505612) (.lf 11998406 28442190)) (.spT (.lf 8963721 21392323) (.lf 11951628 28301858))) (.spC (.spT (.lf 8937528 21284444) (.lf 11916704 28173789)) (.spT (.lf 8902684 21171926) (.lf 11870245 28034412))))) (.spC (.spC (.spC (.spT (.lf 8877164 21065976) (.lf 11836219 27908790)) (.spT (.lf 8851208 20970622) (.lf 11801610 27793428))) (.spC (.spT (.lf 8825335 20772128) (.lf 11767114 27666922)) (.spT (.lf 8790895 20672754) (.lf 11721193 27540640)))) (.spC (.spC (.spT (.lf 8773900 20583745) (.lf 11698533 27438354)) (.spT (.lf 8739694 20394007) (.lf 11652925 27312931))) (.spC (.spT (.lf 8631730 20282302) (.lf 11630121 27187686)) (.spT (.lf 8688584 20207205) (.lf 11584779 27085668)))))) (.spC (.spC (.spC (.spC (.spT (.lf 8672360 20100676) (.lf 11563147 26966295)) (.spT (.lf 8647002 20019320) (.lf 11529336 26864864))) (.spC (.spT (.lf 8621686 19938074) (.lf 11495581 26763575)) (.spT (.lf 8417359 19666806) (.lf 11461935 26651423)))) (.spC (.spC (.spT (.lf 8400725 19590413) (.lf 11439285 26561228)) (.spT (.lf 8376138 19504793) (.lf 11405804 26455205))) (.spC (.spT (.spC (.lf 8359842 19435004) (.lf 8359842 19435004)) (.lf 11383614 26371894)) (.spT (.spC (.lf 8335398 19344336) (.spT (.lf 6857663 15858429) (.lf 8359818 19319916))) (.lf 11350329 26260942))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 6844513 15819911) (.lf 8343787 19274761)) (.spT (.lf 6831184 15777893) (.lf 8327538 19226014))) (.lf 11328564 26161855)) (.spT (.spC (.spT (.lf 6814539 15736593) (.lf 8307247 19176312)) (.spT (.lf 6804566 15692999) (.lf 8295090 19127685))) (.lf 11300960 26079044))) (.spC (.spT (.spC (.spT (.lf 6726583 15590502) (.lf 8278871 19083151)) (.spT (.lf 6713445 15548815) (.lf 8262701 19034642))) (.lf 11273356 25985192)) (.spT (.spC (.spT (.lf 6764772 15513467) (.lf 8246579 18992493)) (.spT (.lf 6758153 15468457) (.lf 8238510 18944079))) (.lf 11251359 25897204)))) (.spC (.spC (.spT (.spC (.spT (.lf 6712943 15424021) (.lf 8222552 18892910)) (.spT (.lf 6731862 15398627) (.lf 8206461 18860727))) (.lf 11218578 25809686)) (.spT (.spC (.spT (.lf 6686733 15349150) (.lf 8190448 18804495)) (.spT (.lf 6641691 15259943) (.lf 8174388 18772376))) (.lf 11196688 25722126))) (.spC (.spT (.spC (.spT (.lf 6660600 15272734) (.lf 8158438 18714575)) (.spT (.lf 6622220 15180383) (.lf 8150424 18682519))) (.lf 11174840 25634737)) (.spT (.spC (.spT (.lf 6602799 15143900) (.lf 8126522 18635765)) (.spT (.lf 6596301 15107344) (.lf 8118524 18595772))) (.lf 11153036 25558421))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B13_sub_14_p0 c4_B13_sub_14_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B13_sub_14_p2 c4_B13_sub_14_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B13_sub_14_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) c4_B13_sub_14_p5 c4_B13_sub_14_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B13_sub_14_p7 c4_B13_sub_14_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) c4_B13_sub_14_p9 c4_B13_sub_14_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) c4_B13_sub_14_p11 c4_B13_sub_14_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) c4_B13_sub_14_p13 c4_B13_sub_14_p14)))))

private theorem c4_B13_sub_15_p0 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 24970772 62500995) (.lf 24970772 62500995)) (.spC (.lf 24392299 60283513) (.lf 24392299 60283513))) (.spC (.spC (.lf 24040957 58591312) (.lf 24040957 58591312)) (.spC (.lf 23784458 57192226) (.lf 23784458 57192226)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_15_p1 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 23560103 56018956) (.lf 23560103 56018956)) (.spC (.lf 23422592 55102220) (.lf 23422592 55102220))) (.spC (.spC (.lf 23308536 54280725) (.lf 23308536 54280725)) (.spC (.lf 23240315 53598524) (.lf 23240315 53598524)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_15 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 24970772 62500995) (.lf 24970772 62500995)) (.spC (.lf 24392299 60283513) (.lf 24392299 60283513))) (.spC (.spC (.lf 24040957 58591312) (.lf 24040957 58591312)) (.spC (.lf 23784458 57192226) (.lf 23784458 57192226)))) (.spC (.spC (.spC (.lf 23560103 56018956) (.lf 23560103 56018956)) (.spC (.lf 23422592 55102220) (.lf 23422592 55102220))) (.spC (.spC (.lf 23308536 54280725) (.lf 23308536 54280725)) (.spC (.lf 23240315 53598524) (.lf 23240315 53598524))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B13_sub_15_p0 c4_B13_sub_15_p1)

private theorem c4_B13_sub_16_p0 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 41198143 103587977) (.lf 41198143 103587977)) (.spC (.lf 40957687 101463948) (.lf 40957687 101463948))) (.spC (.spC (.lf 40878003 99829954) (.lf 40878003 99829954)) (.spC (.lf 40838161 98515164) (.lf 40838161 98515164)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_16_p1 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 40837655 97442261) (.lf 40837655 97442261)) (.spC (.lf 40997177 96644650) (.lf 40997177 96644650))) (.spC (.lf 41157950 95642163) (.lf 41157950 95642163))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_16 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 41198143 103587977) (.lf 41198143 103587977)) (.spC (.lf 40957687 101463948) (.lf 40957687 101463948))) (.spC (.spC (.lf 40878003 99829954) (.lf 40878003 99829954)) (.spC (.lf 40838161 98515164) (.lf 40838161 98515164)))) (.spC (.spC (.spC (.lf 40837655 97442261) (.lf 40837655 97442261)) (.spC (.lf 40997177 96644650) (.lf 40997177 96644650))) (.spC (.lf 41157950 95642163) (.lf 41157950 95642163)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B13_sub_16_p0 c4_B13_sub_16_p1)

theorem c4_B13_sub_17 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 73735032 185248058) (.lf 73735032 185248058)) (.spC (.lf 74604207 182205945) (.lf 74604207 182205945))) (.spC (.spC (.lf 75627907 180440111) (.lf 75627907 180440111)) (.spC (.lf 76743363 179399019) (.lf 76743363 179399019)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_18 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 138611974 352304157) (.lf 138611974 352304157)) (.spC (.lf 141619334 349843590) (.lf 141619334 349843590))) (.spC (.spC (.lf 144422056 348986838) (.lf 144422056 348986838)) (.lf 145846337 348701982))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_19 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 270259248 691908234) (.lf 270259248 691908234)) (.spC (.lf 283231692 692448753) (.lf 283231692 692448753))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_20 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 439877228 1156223127) (.lf 521335973 1392453490)) (.lf 534917872 1392453490)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_21 :
    evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 855511561 2332670484) (.lf 1013939628 2800033282)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 9312862 22166459) (.lf 12163738 29008562)) (.spT (.lf 9276554 22050868) (.lf 12116316 28866296))) (.spC (.spT (.lf 9249447 21834804) (.lf 12080911 28724699)) (.spT (.lf 9119373 21626354) (.lf 12033812 28583401)))) (.spC (.spC (.spT (.lf 8998804 21505612) (.lf 11998406 28442190)) (.spT (.lf 8963721 21392323) (.lf 11951628 28301858))) (.spC (.spT (.lf 8937528 21284444) (.lf 11916704 28173789)) (.spT (.lf 8902684 21171926) (.lf 11870245 28034412))))) (.spC (.spC (.spC (.spT (.lf 8877164 21065976) (.lf 11836219 27908790)) (.spT (.lf 8851208 20970622) (.lf 11801610 27793428))) (.spC (.spT (.lf 8825335 20772128) (.lf 11767114 27666922)) (.spT (.lf 8790895 20672754) (.lf 11721193 27540640)))) (.spC (.spC (.spT (.lf 8773900 20583745) (.lf 11698533 27438354)) (.spT (.lf 8739694 20394007) (.lf 11652925 27312931))) (.spC (.spT (.lf 8631730 20282302) (.lf 11630121 27187686)) (.spT (.lf 8688584 20207205) (.lf 11584779 27085668)))))) (.spC (.spC (.spC (.spC (.spT (.lf 8672360 20100676) (.lf 11563147 26966295)) (.spT (.lf 8647002 20019320) (.lf 11529336 26864864))) (.spC (.spT (.lf 8621686 19938074) (.lf 11495581 26763575)) (.spT (.lf 8417359 19666806) (.lf 11461935 26651423)))) (.spC (.spC (.spT (.lf 8400725 19590413) (.lf 11439285 26561228)) (.spT (.lf 8376138 19504793) (.lf 11405804 26455205))) (.spC (.spT (.spC (.lf 8359842 19435004) (.lf 8359842 19435004)) (.lf 11383614 26371894)) (.spT (.spC (.lf 8335398 19344336) (.spT (.lf 6857663 15858429) (.lf 8359818 19319916))) (.lf 11350329 26260942))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 6844513 15819911) (.lf 8343787 19274761)) (.spT (.lf 6831184 15777893) (.lf 8327538 19226014))) (.lf 11328564 26161855)) (.spT (.spC (.spT (.lf 6814539 15736593) (.lf 8307247 19176312)) (.spT (.lf 6804566 15692999) (.lf 8295090 19127685))) (.lf 11300960 26079044))) (.spC (.spT (.spC (.spT (.lf 6726583 15590502) (.lf 8278871 19083151)) (.spT (.lf 6713445 15548815) (.lf 8262701 19034642))) (.lf 11273356 25985192)) (.spT (.spC (.spT (.lf 6764772 15513467) (.lf 8246579 18992493)) (.spT (.lf 6758153 15468457) (.lf 8238510 18944079))) (.lf 11251359 25897204)))) (.spC (.spC (.spT (.spC (.spT (.lf 6712943 15424021) (.lf 8222552 18892910)) (.spT (.lf 6731862 15398627) (.lf 8206461 18860727))) (.lf 11218578 25809686)) (.spT (.spC (.spT (.lf 6686733 15349150) (.lf 8190448 18804495)) (.spT (.lf 6641691 15259943) (.lf 8174388 18772376))) (.lf 11196688 25722126))) (.spC (.spT (.spC (.spT (.lf 6660600 15272734) (.lf 8158438 18714575)) (.spT (.lf 6622220 15180383) (.lf 8150424 18682519))) (.lf 11174840 25634737)) (.spT (.spC (.spT (.lf 6602799 15143900) (.lf 8126522 18635765)) (.spT (.lf 6596301 15107344) (.lf 8118524 18595772))) (.lf 11153036 25558421))))))) = true) ∧
    (evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 24970772 62500995) (.lf 24970772 62500995)) (.spC (.lf 24392299 60283513) (.lf 24392299 60283513))) (.spC (.spC (.lf 24040957 58591312) (.lf 24040957 58591312)) (.spC (.lf 23784458 57192226) (.lf 23784458 57192226)))) (.spC (.spC (.spC (.lf 23560103 56018956) (.lf 23560103 56018956)) (.spC (.lf 23422592 55102220) (.lf 23422592 55102220))) (.spC (.spC (.lf 23308536 54280725) (.lf 23308536 54280725)) (.spC (.lf 23240315 53598524) (.lf 23240315 53598524))))) = true) ∧
    (evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 41198143 103587977) (.lf 41198143 103587977)) (.spC (.lf 40957687 101463948) (.lf 40957687 101463948))) (.spC (.spC (.lf 40878003 99829954) (.lf 40878003 99829954)) (.spC (.lf 40838161 98515164) (.lf 40838161 98515164)))) (.spC (.spC (.spC (.lf 40837655 97442261) (.lf 40837655 97442261)) (.spC (.lf 40997177 96644650) (.lf 40997177 96644650))) (.spC (.lf 41157950 95642163) (.lf 41157950 95642163)))) = true) ∧
    (evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 73735032 185248058) (.lf 73735032 185248058)) (.spC (.lf 74604207 182205945) (.lf 74604207 182205945))) (.spC (.spC (.lf 75627907 180440111) (.lf 75627907 180440111)) (.spC (.lf 76743363 179399019) (.lf 76743363 179399019)))) = true) ∧
    (evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 138611974 352304157) (.lf 138611974 352304157)) (.spC (.lf 141619334 349843590) (.lf 141619334 349843590))) (.spC (.spC (.lf 144422056 348986838) (.lf 144422056 348986838)) (.lf 145846337 348701982))) = true) ∧
    (evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 270259248 691908234) (.lf 270259248 691908234)) (.spC (.lf 283231692 692448753) (.lf 283231692 692448753))) = true) ∧
    (evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 439877228 1156223127) (.lf 521335973 1392453490)) (.lf 534917872 1392453490)) = true) ∧
    (evalC4Tree fn4_B13_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 855511561 2332670484) (.lf 1013939628 2800033282)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) :=
  ⟨c4_B13_sub_14, c4_B13_sub_15, c4_B13_sub_16, c4_B13_sub_17, c4_B13_sub_18, c4_B13_sub_19, c4_B13_sub_20, c4_B13_sub_21, c4_B13_bot_s0_3⟩
